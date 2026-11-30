-- Prove2me | solution 1 for Matrix.IsHermitian.apply_eigenvectorBasisToEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:15.583934+00:00
-- url     : https://prove2.me/submissions/25aed012-e63e-43c3-8d32-955a27dadad6

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
open Matrix.IsHermitian
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
namespace Matrix.IsHermitian
theorem _root_.solution (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (hA.eigenvectorBasisToEuclideanLin i) =
      (hA.eigenvaluesToEuclideanLin i : 𝕜) • hA.eigenvectorBasisToEuclideanLin i := by
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace i
end Matrix.IsHermitian
