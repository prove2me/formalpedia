-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.one_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:43:12.696686+00:00
-- url     : https://prove2.me/submissions/2e9d4ec6-37bf-47b3-986f-77f20a81e437

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Theorems.hex_bc.hex_b6.Thm_GlobalTheory_UltrametricLineBounds_mul_le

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
theorem _root_.solution {a b : K} {s : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ s) : ‖a * b‖ ≤ s := by
  simpa using mul_le ha hb
end GlobalTheory.UltrametricLineBounds
