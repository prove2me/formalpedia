-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_stereo.continuous_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:01:05.252058+00:00
-- url     : https://prove2.me/submissions/79a1d65b-0e9d-443d-949e-0bbf17ce2ab0

import Mathlib
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Definitions.hex_ba.hex_e0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LintegralStereo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_stereo
open MeasureTheory Set GroundTheory.Heights₂.Heights.FlagBundles
open scoped ENNReal NNReal
noncomputable section
namespace PositivityTheory.Xgp.fib_stereo
theorem _root_.solution : Continuous ht := by
  unfold ht
  fun_prop (disch := (intro x; positivity))
end PositivityTheory.Xgp.fib_stereo
