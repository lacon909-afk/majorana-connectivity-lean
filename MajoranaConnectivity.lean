import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MajoranaConnectivity

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

abbrev Form (A : Type*) [AddCommMonoid A] [Module ℝ A] := A →ₗ[ℝ] A →ₗ[ℝ] ℝ

def Invariant (B : Form A) : Prop :=
  ∀ x y z : A, B (x * y) z = B x (y * z)

def Nondegenerate (B : Form A) : Prop :=
  ∀ x : A, (∀ y : A, B x y = 0) → x = 0

def Norton (B : Form A) : Prop :=
  ∀ x y : A, 0 ≤ B (x * x) (y * y) - B (x * y) (x * y)

def IsSimpleAlgebra (A : Type*) [NonUnitalNonAssocCommRing A] [Module ℝ A] : Prop :=
  ∀ I : Submodule ℝ A, (∀ x y : A, y ∈ I → x * y ∈ I) → I = ⊥ ∨ I = ⊤

private theorem square_annihilates {B : Form A} (hB : Invariant B)
    (hnd : Nondegenerate B) (hN : Norton B) {C : NonUnitalSubalgebra ℝ A}
    {x : A} (hx : ∀ a ∈ C, x * a = 0) : ∀ a ∈ C, (x * x) * a = 0 := by
  intro a ha
  apply hnd
  intro y
  have hzero : B (x * x) (a * a) = 0 := by
    rw [hB, hx (a * a) (C.mul_mem ha ha), map_zero]
  let c : ℝ := B (x * x) (y * y) - B (x * y) (x * y)
  let d : ℝ := B ((x * x) * a) y
  have hp (t : ℝ) : 0 ≤ c * (t * t) + (2 * d) * t + 0 := by
    have hn := hN x (a + t • y)
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hx a ha, zero_add,
      LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hzero] at hn
    rw [mul_comm y a, ← hB (x * x) a y] at hn
    convert hn using 1
    dsimp [c, d]
    ring
  have hd := discrim_le_zero hp
  simp only [discrim, mul_zero, sub_zero] at hd
  change d = 0
  nlinarith [sq_nonneg (2 * d)]

/-- The annihilator of a subalgebra is closed under multiplication. -/
def annihilator {B : Form A} (hB : Invariant B) (hnd : Nondegenerate B)
    (hN : Norton B) (C : NonUnitalSubalgebra ℝ A) : NonUnitalSubalgebra ℝ A where
  carrier := {x | ∀ a ∈ C, x * a = 0}
  zero_mem' := by intro a _; exact zero_mul a
  add_mem' := by
    intro x y hx hy a ha
    rw [add_mul, hx a ha, hy a ha, add_zero]
  smul_mem' := by
    intro s x hx a ha
    rw [smul_mul_assoc, hx a ha, smul_zero]
  mul_mem' := by
    intro x y hx hy a ha
    have hx2 := square_annihilates hB hnd hN hx a ha
    have hy2 := square_annihilates hB hnd hN hy a ha
    have hxy (w : A) (hw : w ∈ C) : (x + y) * w = 0 := by
      rw [add_mul, hx w hw, hy w hw, add_zero]
    have h := square_annihilates hB hnd hN hxy a ha
    simp only [add_mul, mul_add, hx2, hy2, zero_add, add_zero, mul_comm y x] at h
    have htwo : (2 : ℝ) • ((x * y) * a) = 0 := by rwa [two_smul]
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private def axisLine (a : A) (ha : a * a = a) : NonUnitalSubalgebra ℝ A where
  toSubmodule := Submodule.span ℝ {a}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨r * s, by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ha]⟩

open NonUnitalAlgebra in
/-- Two sets with zero cross-products generate subalgebras with zero cross-products
when the first set consists of idempotents. -/
theorem adjoin_annihilates {B : Form A} (hB : Invariant B)
    (hnd : Nondegenerate B) (hN : Norton B) {S T : Set A}
    (hS : ∀ a ∈ S, a * a = a) (hm : ∀ a ∈ S, ∀ b ∈ T, a * b = 0) :
    ∀ u ∈ adjoin ℝ S, ∀ v ∈ adjoin ℝ T, u * v = 0 := by
  have hs : adjoin ℝ S ≤ annihilator hB hnd hN (adjoin ℝ T) := by
    apply adjoin_le
    intro a ha
    change ∀ v ∈ adjoin ℝ T, a * v = 0
    have ht : adjoin ℝ T ≤ annihilator hB hnd hN (axisLine a (hS a ha)) := by
      apply adjoin_le
      intro b hb w hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [mul_smul_comm, mul_comm b a, hm a ha b hb, smul_zero]
    intro v hv
    have hva := ht hv a (Submodule.subset_span (Set.mem_singleton a))
    simpa only [mul_comm] using hva
  exact fun u hu v hv => hs hu v hv

private def commutingSum (C D : NonUnitalSubalgebra ℝ A)
    (h : ∀ c ∈ C, ∀ d ∈ D, c * d = 0) : NonUnitalSubalgebra ℝ A where
  carrier := {z | ∃ c ∈ C, ∃ d ∈ D, z = c + d}
  zero_mem' := ⟨0, C.zero_mem, 0, D.zero_mem, (add_zero 0).symm⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, d, hd, rfl⟩ ⟨e, he, f, hf, rfl⟩
    exact ⟨c + e, C.add_mem hc he, d + f, D.add_mem hd hf, add_add_add_comm c d e f⟩
  smul_mem' := by
    rintro r _ ⟨c, hc, d, hd, rfl⟩
    exact ⟨r • c, C.smul_mem r hc, r • d, D.smul_mem r hd, smul_add r c d⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, d, hd, rfl⟩ ⟨e, he, f, hf, rfl⟩
    refine ⟨c * e, C.mul_mem hc he, d * f, D.mul_mem hd hf, ?_⟩
    simp only [add_mul, mul_add, h c hc f hf, mul_comm d e, h e he d hd,
      zero_add, add_zero]

def nonannihilationGraph (X : Set A) : SimpleGraph X where
  Adj u v := u ≠ v ∧ u.val * v.val ≠ 0
  symm u v h := ⟨Ne.symm h.1, by simpa only [mul_comm] using h.2⟩
  loopless _ h := h.1 rfl

open NonUnitalAlgebra in
/-- A simple real algebra with Norton inequality has a connected generating-idempotent graph. -/
theorem connected_of_simple (hsimple : IsSimpleAlgebra A) {B : Form A} (hB : Invariant B)
    (hnd : Nondegenerate B) (hN : Norton B) {X : Set A}
    (hX : X.Nonempty) (hid : ∀ x ∈ X, x * x = x) (hnz : ∀ x ∈ X, x ≠ 0)
    (hgen : adjoin ℝ X = ⊤) : (nonannihilationGraph X).Connected := by
  rcases hX with ⟨start, hstart⟩
  let root : X := ⟨start, hstart⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  intro v
  by_contra hv
  let S : Set A := {a | ∃ x : X, (nonannihilationGraph X).Reachable root x ∧ x.val = a}
  let T : Set A := {a | ∃ x : X, ¬ (nonannihilationGraph X).Reachable root x ∧ x.val = a}
  have hS : ∀ a ∈ S, a * a = a := fun a ⟨x, _, he⟩ => he ▸ hid x x.property
  have hST : ∀ a ∈ S, ∀ b ∈ T, a * b = 0 := by
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
    by_contra hne
    apply hy
    have hxy : x ≠ y := by
      rintro rfl
      exact hy hx
    exact hx.trans (SimpleGraph.Adj.reachable (G := nonannihilationGraph X) ⟨hxy, hne⟩)
  let C := adjoin ℝ S
  let D := adjoin ℝ T
  have hCD : ∀ c ∈ C, ∀ d ∈ D, c * d = 0 := adjoin_annihilates hB hnd hN hS hST
  have hsum : commutingSum C D hCD = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply adjoin_le
    intro a ha
    by_cases hr : (nonannihilationGraph X).Reachable root ⟨a, ha⟩
    · exact ⟨a, subset_adjoin ℝ (show a ∈ S from ⟨⟨a, ha⟩, hr, rfl⟩),
        0, D.zero_mem, (add_zero a).symm⟩
    · exact ⟨0, C.zero_mem, a, subset_adjoin ℝ (show a ∈ T from ⟨⟨a, ha⟩, hr, rfl⟩),
        (zero_add a).symm⟩
  have hspan (a : A) : a ∈ commutingSum C D hCD := by rw [hsum]; exact Set.mem_univ a
  have habsorb {z c : A} (hc : c ∈ C) : z * c ∈ C := by
    obtain ⟨p, hp, q, hq, rfl⟩ := hspan z
    simpa only [add_mul, mul_comm q c, hCD c hc q hq, add_zero] using C.mul_mem hp hc
  have hxC : start ∈ C := subset_adjoin ℝ
    (show start ∈ S from ⟨root, SimpleGraph.Reachable.refl _, rfl⟩)
  have hvD : v.val ∈ D := subset_adjoin ℝ (show v.val ∈ T from ⟨v, hv, rfl⟩)
  rcases hsimple C.toSubmodule (fun _ _ hc => habsorb hc) with hI0 | hI1
  · exact hnz start hstart (by simpa [hI0] using (show start ∈ C.toSubmodule from hxC))
  · have hvI : v.val ∈ C.toSubmodule := by rw [hI1]; exact Submodule.mem_top
    have hz := hCD v.val hvI v.val hvD
    exact hnz v.val v.property ((hid v.val v.property).symm.trans hz)

open NonUnitalAlgebra in
/-- The assumptions used in the simple Majorana case of Question 9.6 and Problem 3.12. -/
theorem majorana_connected (hsimple : IsSimpleAlgebra A) {B : Form A} (hB : Invariant B)
    (hpos : ∀ x : A, x ≠ 0 → 0 < B x x) (hN : Norton B) {X : Set A}
    (hX : X.Nonempty) (hid : ∀ x ∈ X, x * x = x) (hnz : ∀ x ∈ X, x ≠ 0)
    (hgen : adjoin ℝ X = ⊤) : (nonannihilationGraph X).Connected := by
  apply connected_of_simple hsimple hB _ hN hX hid hnz hgen
  intro x hx
  by_contra h
  exact (ne_of_gt (hpos x h)) (hx x)

end MajoranaConnectivity

#print axioms MajoranaConnectivity.majorana_connected
