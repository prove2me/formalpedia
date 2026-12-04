-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.radA_lt_inv_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:17:35.742272+00:00
-- url     : https://prove2.me/submissions/5aaab1e0-14e8-4653-9f90-5cbfaa5af25c

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox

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
theorem _root_.solution : radA p < (p : ℝ)⁻¹ := by
  have h := pow_lt_pow_right_of_lt_one₀ (inv_p_pos (p := p)) inv_p_lt_one hp.out.one_lt
  rw [pow_one] at h
  exact h
end GroundTheory.PAdicHodge.WABridge
