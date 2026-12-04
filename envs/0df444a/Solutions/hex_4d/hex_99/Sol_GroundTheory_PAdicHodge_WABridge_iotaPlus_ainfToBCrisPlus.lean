-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.iotaPlus_ainfToBCrisPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:20:19.127587+00:00
-- url     : https://prove2.me/submissions/6a0274bd-0f22-4f7b-8fb7-eb0f8e99a5f5

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_29.hex_5f.Thm_GroundTheory_PAdicHodge_ACris_iota_algebraMap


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
theorem _root_.solution (a : AInf ℂ_[p] p) :
    iotaPlus ℂ_[p] p (ainfToBCrisPlus p a) =
      toBDeRhamPlus (normInteger ℂ_[p]) p (algebraMap _ 𝔸 a) := by
  rw [ainfToBCrisPlus, RingHom.comp_apply, iotaPlus_algebraMap, iota_algebraMap]
  rfl
end GroundTheory.PAdicHodge.WABridge
