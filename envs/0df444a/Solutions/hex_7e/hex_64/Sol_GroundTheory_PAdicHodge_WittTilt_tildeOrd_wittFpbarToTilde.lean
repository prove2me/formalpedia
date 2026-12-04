-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.tildeOrd_wittFpbarToTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:20:58.18258+00:00
-- url     : https://prove2.me/submissions/ae64d5b0-cf2d-4d6d-af5a-08dd94c1f8b9

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_6f.hex_5e.Thm_GroundTheory_PAdicHodge_WittTilt_red_wittFpbarToWC_unit_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
open PhiGamma EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (n : ℤ) (u : W̄ˣ)
    (h : IsUnit (wittFpbarToTilde p ((algebraMap W̄ (WFrac p) p) ^ n * algebraMap W̄ (WFrac p) u))) :
    (𝓣).tildeOrd h.unit = n := by
  rw [(𝓣).tildeOrd_eq (b := wittFpbarToEdag p _) (by rw [IsUnit.unit_spec]; rfl)]
  show (𝓣).ordB (wittFpbarToB p _) = n
  rw [wittFpbarToB_zpow_mul]
  exact (𝓣).ordB_piB_zpow_mul n (red_wittFpbarToWC_unit_ne_zero u)
end GroundTheory.PAdicHodge.WittTilt
