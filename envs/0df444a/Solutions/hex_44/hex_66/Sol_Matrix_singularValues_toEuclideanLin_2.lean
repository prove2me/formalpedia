-- Prove2me | solution 2 for Matrix.singularValues_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:45.889462+00:00
-- url     : https://prove2.me/submissions/73eeadd3-cb46-418e-9460-b251d155d73c

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
theorem solution (A : Matrix m n 𝕜) :
    A.singularValues = A.toEuclideanLin.singularValues := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold A.singularValues; try unfold A.toEuclideanLin.singularValues; first | rfl | ring | abel | norm_num | simp_all | grind)
