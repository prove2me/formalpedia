-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:26:18.98586+00:00
-- url     : https://prove2.me/submissions/9a2aafe1-2504-4c08-8fdb-352ee1c847dc

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Theorems.hex_88.hex_e5.Thm_GlobalTheory_UltrametricLineBounds_add_le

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
namespace GlobalTheory.UltrametricLineBounds
theorem _root_.solution {a b : K} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add_le ha (by rwa [norm_neg])
end GlobalTheory.UltrametricLineBounds
