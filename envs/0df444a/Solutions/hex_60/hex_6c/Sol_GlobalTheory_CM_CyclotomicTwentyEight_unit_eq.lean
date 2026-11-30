-- Prove2me | solution 1 for GlobalTheory.CM.CyclotomicTwentyEight.unit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:53.374745+00:00
-- url     : https://prove2.me/submissions/ab315563-cac3-467c-bf83-d219e477e81c

import Mathlib
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.CyclotomicTwentyEight
namespace GlobalTheory.CM.CyclotomicTwentyEight
theorem _root_.solution : (-z + z ^ 3 - z ^ 9) * (z ^ 3 + z ^ 7) = 1 := by
  linear_combination ((-1) * z ^ 0 + (-1) * z ^ 2 + (-1) * z ^ 4) * z_root
end GlobalTheory.CM.CyclotomicTwentyEight
