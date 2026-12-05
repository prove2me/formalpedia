-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.pow_iterate_rootRadius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:48:11.813981+00:00
-- url     : https://prove2.me/submissions/8e916584-19ef-45d6-807b-fb20b8d2cd8d

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_95.hex_9b.Thm_GroundTheory_PAdicHodge_WABridge_coe_iterate_powRadius
import Theorems.hex_87.hex_6e.Thm_GroundTheory_PAdicHodge_WABridge_iterate_powRadius_rootRadius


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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (c : Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (((frob ℂ_[p] p).rootRadius^[k] c : Set.Ioo (0 : ℝ) 1) : ℝ) ^ (p ^ k) = c := by
  rw [← coe_iterate_powRadius, iterate_powRadius_rootRadius]
end GroundTheory.PAdicHodge.WABridge
