-- Prove2me | solution 1 for GlobalTheory.T.log_le_twenty_mul_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:53.351148+00:00
-- url     : https://prove2.me/submissions/8003bdc9-984b-4e58-8ddc-5f30d02ab922

import Mathlib
import Definitions.hex_e7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogThetaWeightSizeLe
import Definitions.hex_6d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogThetaWeightSizeLeStatement
import Theorems.hex_c4.hex_8b.Thm_GlobalTheory_log_theta_weight_size_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (f r Lb S sz : ℝ), 1 ≤ f → 1 ≤ r → 1 ≤ Lb → Real.log (f * r) ≤ Lb → (∃ N : ℕ, S = N) → Real.log S ≤ 10 * Lb → 0 ≤ sz → sz ≤ (1 + r) * S + r * f * (4 * (f * r + 1) + 1) → Real.log sz ≤ 20 * Lb := by
  first | exact @GlobalTheory.log_theta_weight_size_le | exact GlobalTheory.log_theta_weight_size_le | (intros; apply GlobalTheory.log_theta_weight_size_le <;> assumption)
end _root_.GlobalTheory.T
