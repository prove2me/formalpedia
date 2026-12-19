-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.wittFpbarToAway_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:02:22.527432+00:00
-- url     : https://prove2.me/submissions/2d2376d6-11bd-49d5-a396-fbf52970ab96

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector PhiGamma EigenWitt ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (w : W̄) :
    wittFpbarToAway p (algebraMap W̄ (WFrac p) w) = algebraMap (AInf ℂ_[p] p) 𝔸 (wittToAInf w) :=
  IsLocalization.lift_eq _ w
end GroundTheory.PAdicHodge.WittTilt
