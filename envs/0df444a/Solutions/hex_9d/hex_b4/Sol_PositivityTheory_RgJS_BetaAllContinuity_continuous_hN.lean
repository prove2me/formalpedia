-- Prove2me | solution 1 for PositivityTheory.RgJS.BetaAllContinuity.continuous_hN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:34:44.713278+00:00
-- url     : https://prove2.me/submissions/ca179b3c-2b84-4d39-8db0-fdc47de585a9

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_f9.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ContinuityOfH_BetaAllOfGenerating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.BetaAllContinuity
variable {m : ℕ}
namespace PositivityTheory.RgJS.BetaAllContinuity
theorem _root_.solution (p : ℕ) : Continuous fun α : Fin m → ℂ => hN p α := by
  unfold hN
  fun_prop
end PositivityTheory.RgJS.BetaAllContinuity
