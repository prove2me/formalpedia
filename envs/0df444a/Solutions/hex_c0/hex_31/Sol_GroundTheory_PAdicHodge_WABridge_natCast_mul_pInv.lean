-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.natCast_mul_pInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:20:22.520883+00:00
-- url     : https://prove2.me/submissions/29f8210b-edad-43f7-890d-246d3e49baa3

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge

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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution : (p : BCrisPlus ℂ_[p] p) * pInv p = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := BCrisPlus ℂ_[p] p) (p : ACris ℂ_[p] p)
  rwa [map_natCast] at h
end GroundTheory.PAdicHodge.WABridge
