-- Prove2me | solution 1 for GlobalTheory.Sieg.ThQuot.ee_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:48.93646+00:00
-- url     : https://prove2.me/submissions/492c1cc4-83f9-4788-ad57-910a6d4d4193

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductEqOddThetaProductQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.ThQuot
namespace GlobalTheory.Sieg.ThQuot
theorem _root_.solution (z : ℂ) : ee z ≠ 0 := Complex.exp_ne_zero _
end GlobalTheory.Sieg.ThQuot
