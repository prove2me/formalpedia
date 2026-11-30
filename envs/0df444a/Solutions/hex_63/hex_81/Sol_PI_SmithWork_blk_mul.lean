-- Prove2me | solution 1 for PI.SmithWork.blk_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:40.407205+00:00
-- url     : https://prove2.me/submissions/e5fa095f-4a18-4278-9898-ea91649ca9a4

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
import Theorems.hex_8d.hex_8c.Thm_PI_SmithWork_blk_zero_zero
import Theorems.hex_6c.hex_6a.Thm_PI_SmithWork_blk_zero_succ
import Theorems.hex_2d.hex_c0.Thm_PI_SmithWork_blk_succ_zero
import Theorems.hex_81.hex_a8.Thm_PI_SmithWork_blk_succ_succ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.SmithWork.blk_zero_zero
attribute [local simp] PI.SmithWork.blk_zero_succ
attribute [local simp] PI.SmithWork.blk_succ_zero
attribute [local simp] PI.SmithWork.blk_succ_succ

set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R]
variable {n : ℕ}
namespace PI.SmithWork
theorem _root_.solution (b b' : R) (D D' : Matrix (Fin n) (Fin n) R) :
    blk b D * blk b' D' = blk (b * b') (D * D') := by
  ext a c
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun k => ?_) c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
end PI.SmithWork
