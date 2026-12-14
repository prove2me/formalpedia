-- Prove2me | solution 2 for Newton.SuNAlgebra.lie_matrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:53.866155+00:00
-- url     : https://prove2.me/submissions/3dfbff47-2351-4594-a819-5730f359359d

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
theorem solution (A B : SuNAlgebra N) :
    (⁅A, B⁆ : SuNAlgebra N).matrix = ⁅A.matrix, B.matrix⁆ := by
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
  | (try unfold SuNAlgebra; try unfold matrix; try unfold A.matrix; first | rfl | ring | abel | norm_num | simp_all | grind)
