-- Prove2me | solution 1 for GlobalTheory.MatLog.logS_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:50.769136+00:00
-- url     : https://prove2.me/submissions/6242b1a7-5dd4-4b07-a401-f90229963d23

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
import Theorems.hex_be.hex_01.Thm_P2M_GlobalTheory_MatLog_norm_logS_le__df254333a3bf
import Theorems.hex_41.hex_3a.Thm_GlobalTheory_MatLog_exp_add_comm
import Theorems.hex_ad.hex_a8.Thm_GlobalTheory_MatLog_exp_logS_comm
import Theorems.hex_57.hex_57.Thm_GlobalTheory_MatLog_eq_zero_of_exp_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatLog
open NormedSpace
namespace GlobalTheory.MatLog
theorem _root_.solution {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (y w : A) (hy : ‖y‖ ≤ 1 / 4)
    (hw' : ‖w - 1‖ ≤ 1 / 4) (hw : w * (1 + y) = 1) : logS (w - 1) = -logS y := by
  have e3 : exp (logS y + logS (w - 1)) = 1 := by
    rw [exp_add_comm, exp_logS_comm y hy, exp_logS_comm _ hw', add_sub_cancel, mul_comm, hw]
  have hz : ‖logS y + logS (w - 1)‖ ≤ 2 / 3 := by
    have a1 := norm_logS_le' hy
    have a2 := norm_logS_le' hw'
    linarith [norm_add_le (logS y) (logS (w - 1))]
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact eq_zero_of_exp_eq_one hz e3
end GlobalTheory.MatLog
