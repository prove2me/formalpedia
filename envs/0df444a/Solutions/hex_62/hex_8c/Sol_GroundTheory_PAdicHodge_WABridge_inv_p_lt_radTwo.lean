-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.inv_p_lt_radTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:17:31.514606+00:00
-- url     : https://prove2.me/submissions/fbe29f68-e13e-4ed8-a47e-284d7e040abe

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Theorems.hex_48.hex_f8.Thm_GroundTheory_PAdicHodge_WAEval_le_rootRadius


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
theorem _root_.solution : (p : ℝ)⁻¹ < radTwo p :=
  inv_p_lt_rhoMid.trans_le (le_rootRadius (rhoMid p))
end GroundTheory.PAdicHodge.WABridge
