-- Prove2me | solution 1 for Matrix.sq_singularValues_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:56.865651+00:00
-- url     : https://prove2.me/submissions/6f899a62-ecc5-413f-9f09-e3f89dcdc6d2

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.singularValues i ^ 2 =
      A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace i :=
  A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace i
end Matrix
