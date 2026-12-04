-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.ainfTilde_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:13:02.039841+00:00
-- url     : https://prove2.me/submissions/ae4d87d1-9bc7-4b2c-b941-29233f6e19df

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_53.hex_bc.Thm_GroundTheory_PAdicHodge_WABridge_ofRad_awayToExt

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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) (a : AInf ℂ_[p] p) :
    ainfTilde p a = (𝓣).ofRad ρ (awayToExt p ρ (algebraMap _ 𝔸 a)) :=
  ofRad_awayToExt _ _ _
end GroundTheory.PAdicHodge.WABridge
