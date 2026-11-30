# 单纯 Majorana 代数的非零乘法图

若实交换代数由一组非零幂等元生成，配备非退化 Frobenius 形式并满足 Norton 不等式，那么单纯性蕴含生成集的非零乘法图连通。图以指定的生成集为顶点，两个不同顶点的乘积非零时连边。Majorana 代数满足定理假设，因而此结论肯定回答了 **Question 9.6** 和同一问题的 **Problem 3.12**。Majorana 代数的 Monster 融合律来自魔群的 Griess 代数。 [原问题与图定义](https://arxiv.org/html/2602.11984v1#S9) · [问题集中的复述](https://arxiv.org/html/2606.30048v1#S3) · [Majorana 公理 M1–M3](https://arxiv.org/pdf/1809.03184#page=12)

## 文件与复现

- [Lean 证明](MajoranaConnectivity.lean) 的主定理为 `MajoranaConnectivity.majorana_connected`。证明使用 Mathlib 的 `NonUnitalAlgebra.adjoin` 和 `SimpleGraph.Connected`，其中单纯性按吸收乘法的实线性子空间定义。
- [论文 PDF](MajoranaConnectivity.pdf) 与 [XeLaTeX 源码](MajoranaConnectivity.tex) 说明零化子、生成子代数和理想之间的推导。

在已配置 Lean 4.21.0 与 Mathlib `v4.21.0` 的 Lake 项目内，运行以下命令。

```sh
lake env lean --trust=0 -DwarningAsError=true MajoranaConnectivity.lean
```

主定理的公理检查输出如下。

```text
'MajoranaConnectivity.majorana_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean 编译器提交为 `6741444a63ee`。验证版本的 Lean 源码 SHA-256 为 `58c32bb57ec82da2c6cdbfcbb4be078e75aec8936818fb0cb08d865b6f195074`。在论文所在目录，用带 CTeX 与 Fandol 字体的 TeX Live 运行两遍 XeLaTeX。

```sh
xelatex -interaction=nonstopmode -halt-on-error MajoranaConnectivity.tex
xelatex -interaction=nonstopmode -halt-on-error MajoranaConnectivity.tex
```

## 先例与结论范围

- Ivanov、Pasechnik、Seress 与 Shpectorov 的作者公开早稿 Lemma 1.10(i) 给出一个广义结合判据。若 `x` 零化子代数 `C`，对任意 `a ∈ C` 取判据中的输入为 `a,x`，第三个乘数取 `x`，即直接得到 `(x²)a = 0`。排版刊本的 Lemma 1.10 陈述为 Majorana 轴与其零特征向量的结合性。 [作者公开早稿](https://www.researchgate.net/publication/222421658_Majorana_representations_of_the_symmetric_group_of_degree_4) · [排版刊样](https://www.academia.edu/110974121/Majorana_representations_of_the_symmetric_group_of_degree_4) · [正式出版](https://doi.org/10.1016/j.jalgebra.2010.07.015)
- Fox 的式 (6.1) 将 Norton 不等式写为结合子算子的正半定性。Castillo-Ramírez 以正半定形式的取等消项推导任意幂等元的零与一特征空间乘法规则。本证明用同一类消项把跨轴零乘积两次传递到生成子代数，并从不连通划分构造实线性理想。 [Fox](https://link.springer.com/article/10.1007/s10231-023-01372-5) · [Castillo-Ramírez 第 3 节](https://arxiv.org/html/2607.03237v3#S3)
- Khasraw、McInroy 与 Shpectorov 的 2018 年预印本 Conjecture 6.2 与正式刊本 Conjecture 6.4 讨论整个 Monster 型本原轴代数类的最细零乘积分解。这里回答单纯 Majorana 代数的连通性。对一般轴代数的已公开反例采用其他融合律，其作者明确指出反例不涵盖 Majorana 情形。 [2018 年预印本](https://arxiv.org/abs/1809.10132) · [正式刊本](https://doi.org/10.1090/tran/7979) · [GitHub 上的邻题及范围说明](https://github.com/Horace-Maxwell/ai4math-results)
- 截至 2026 年 12 月 1 日，已查原问题、相关 arXiv 论文与公开可索引的 GitHub 资料，未见同一连通性结论的公开解答。GitHub 的 `"simple Majorana" "non-annihilation graph"` 匿名仓库与议题查询均无命中，部分补充匿名查询遇到连接限制。
