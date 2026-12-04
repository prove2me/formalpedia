-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.iterate_powRadius_rootRadius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:44:41.390155+00:00
-- url     : https://prove2.me/submissions/538b78e1-c9ea-4fcf-aa78-7ca76b3f4e3f

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_eb.hex_3e.Thm_GroundTheory_PAdicHodge_PhiModule_iterate_succ_apply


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
theorem _root_.solution (c : Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (frob ℂ_[p] p).powRadius^[k] ((frob ℂ_[p] p).rootRadius^[k] c) = c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      (frob ℂ_[p] p).powRadius_rootRadius, ih]
end GroundTheory.PAdicHodge.WABridge
