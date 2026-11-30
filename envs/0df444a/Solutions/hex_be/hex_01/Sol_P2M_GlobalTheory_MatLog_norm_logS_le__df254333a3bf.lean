-- Prove2me | solution 1 for P2M_GlobalTheory_MatLog_norm_logS_le__df254333a3bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:21:55.196133+00:00
-- url     : https://prove2.me/submissions/32dd2067-aaa5-4535-b61b-f435b2724267

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
import Theorems.hex_e2.hex_62.Thm_GlobalTheory_MatLog_norm_logS_le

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
theorem _root_.solution {y : A} (hy : ‖y‖ ≤ 1 / 4) : ‖logS y‖ ≤ 4 / 3 * ‖y‖ := by
  have h0 := norm_nonneg y
  refine (norm_logS_le (by linarith)).trans ?_
  have h1 : (1 - ‖y‖)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith
end GlobalTheory.MatLog
