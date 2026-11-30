-- Prove2me | solution 1 for GlobalTheory.MatLog.norm_term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:33.331239+00:00
-- url     : https://prove2.me/submissions/6c4516ab-424f-4c94-b9d1-8cdaaf3eb264

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
import Theorems.hex_84.hex_e7.Thm_GlobalTheory_MatLog_norm_lc_le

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
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
namespace GlobalTheory.MatLog
theorem _root_.solution (y : A) (k : ℕ) : ‖lc k • y ^ (k + 1)‖ ≤ ‖y‖ * ‖y‖ ^ k := by
  rw [norm_smul, ← pow_succ']
  calc ‖lc k‖ * ‖y ^ (k + 1)‖ ≤ 1 * ‖y‖ ^ (k + 1) :=
        mul_le_mul (norm_lc_le k) (norm_pow_le' y (Nat.succ_pos k)) (norm_nonneg _) zero_le_one
    _ = ‖y‖ ^ (k + 1) := one_mul _
end GlobalTheory.MatLog
