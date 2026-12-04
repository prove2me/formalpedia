-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.lt_rootRadius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:07.963031+00:00
-- url     : https://prove2.me/submissions/7dd626f2-110f-4e6b-b7cb-a0e0b2bb99ff

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_7a.hex_5b.Thm_GroundTheory_PAdicHodge_WAEval_rootRadius_coe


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
theorem _root_.solution (τ : Set.Ioo (0 : ℝ) 1) : (τ : ℝ) < (frob ℂ_[p] p).rootRadius τ := by
  rw [rootRadius_coe]
  have h := Real.rpow_lt_rpow_of_exponent_gt τ.2.1 τ.2.2 (inv_p_lt_one (p := p))
  rwa [Real.rpow_one] at h
end GroundTheory.PAdicHodge.WABridge
