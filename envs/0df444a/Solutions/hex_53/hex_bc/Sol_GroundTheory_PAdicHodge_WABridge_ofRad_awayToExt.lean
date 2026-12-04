-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.ofRad_awayToExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:07:11.500456+00:00
-- url     : https://prove2.me/submissions/216e0726-1f24-41a6-9c89-f982c41ad6e7

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm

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
theorem _root_.solution (ρ ρ' : Set.Ioo (0 : ℝ) 1) (a : 𝔸) :
    (𝓣).ofRad ρ (awayToExt p ρ a) = (𝓣).ofRad ρ' (awayToExt p ρ' a) := by
  let ρ3 : Set.Ioo (0 : ℝ) 1 := ⟨min ρ ρ', lt_min ρ.2.1 ρ'.2.1, min_lt_of_left_lt ρ.2.2⟩
  rw [← (𝓣).ofRad_res (ρ1 := ρ3) (min_le_left _ _), res_awayToExt,
    ← (𝓣).ofRad_res (ρ1 := ρ3) (min_le_right _ _) (awayToExt p ρ' a), res_awayToExt]
end GroundTheory.PAdicHodge.WABridge
