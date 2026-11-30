-- Prove2me | solution 1 for Matrix.singularValues_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:03:08.66659+00:00
-- url     : https://prove2.me/submissions/5036a482-274a-4160-8e36-44174478500d

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) :
    A.singularValues = A.toEuclideanLin.singularValues :=
  rfl
end Matrix
