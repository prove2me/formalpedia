-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.padicToWFrac_padicInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:05:00.168984+00:00
-- url     : https://prove2.me/submissions/07cf1b8b-208a-4524-a82a-22564c28ad68

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon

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
theorem _root_.solution (z : ℤ_[p]) :
    padicToWFrac p (algebraMap ℤ_[p] ℚ_[p] z) = algebraMap W̄ (WFrac p) (padicIntToWittFpbar z) :=
  IsLocalization.lift_eq _ z
end GroundTheory.PAdicHodge.WittTilt
