-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.radTwo_lt_radC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:54:10.805479+00:00
-- url     : https://prove2.me/submissions/288cd88d-e54d-482c-a5da-e0bf5921a15a

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Theorems.hex_81.hex_d8.Thm_GroundTheory_PAdicHodge_WABridge_lt_rootRadius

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
theorem _root_.solution : (radTwo p : ℝ) < radC p := lt_rootRadius (radTwo p)
end GroundTheory.PAdicHodge.WABridge
