-- Prove2me | solution 1 for PositivityTheory.RgJS.BetaAllContinuity.continuous_jt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:49:13.007283+00:00
-- url     : https://prove2.me/submissions/9e383a1b-c43e-435a-bf52-a91b49fd1902

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_f9.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ContinuityOfH_BetaAllOfGenerating
import Theorems.hex_a2.hex_e8.Thm_PositivityTheory_RgJS_BetaAllContinuity_continuous_hZ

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
theorem _root_.solution {m' : ℕ} (l : Fin m' → ℕ) : Continuous fun γ : Fin m → ℂ => jt γ l := by
  unfold jt
  refine Continuous.matrix_det ?_
  exact continuous_pi fun i => continuous_pi fun j => continuous_hZ _
end PositivityTheory.RgJS.BetaAllContinuity
