-- Prove2me | solution 1 for Matrix.singularValues_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:18.304073+00:00
-- url     : https://prove2.me/submissions/8433b006-7984-4d78-920c-94244ce97ae4

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.singularValues i =
      √(A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace i) :=
  A.toEuclideanLin.singularValues_fin finrank_euclideanSpace i
end Matrix
