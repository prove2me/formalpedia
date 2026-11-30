-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:50:26.741454+00:00
-- url     : https://prove2.me/submissions/179cbcbf-e415-4e89-bbe2-95b5210ba46d

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.UltrametricLineBounds
theorem _root_.solution {a b : K} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) : ‖a * b‖ ≤ r * s := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
end GlobalTheory.UltrametricLineBounds
