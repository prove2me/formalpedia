-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.norm_three_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:44:43.489299+00:00
-- url     : https://prove2.me/submissions/1b9a078c-fe7a-4d0b-b118-3c53f819f4ad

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
namespace GlobalTheory.UltrametricLineBounds
theorem _root_.solution : ‖(3 : K)‖ ≤ 1 := by
  simpa using IsUltrametricDist.norm_natCast_le_one K 3
end GlobalTheory.UltrametricLineBounds
