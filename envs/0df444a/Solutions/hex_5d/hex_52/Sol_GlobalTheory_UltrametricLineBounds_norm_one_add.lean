-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.norm_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:40.318966+00:00
-- url     : https://prove2.me/submissions/7049a2a4-33ab-45a3-b38f-f6bfb7e3b4d6

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Theorems.hex_cf.hex_3c.Thm_GlobalTheory_UltrametricLineBounds_norm_add_of_lt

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
theorem _root_.solution {b : K} (h : ‖b‖ < 1) : ‖1 + b‖ = 1 := by
  have := norm_add_of_lt (a := (1 : K)) (b := b) (by simpa using h)
  simpa using this
end GlobalTheory.UltrametricLineBounds
