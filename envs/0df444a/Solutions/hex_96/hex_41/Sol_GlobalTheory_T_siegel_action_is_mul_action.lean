-- Prove2me | solution 1 for GlobalTheory.T.siegel_action_is_mul_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:18.401026+00:00
-- url     : https://prove2.me/submissions/36de0b34-9099-4ab9-8632-357431d1887d

import Mathlib
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulActionStatement
import Theorems.hex_5b.hex_c4.Thm_GlobalTheory_SympUnivGroup_group_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ g : ℕ, (∀ P ∈ cov (siegel g) g, actU 1 P = P) ∧ (∀ γ γ' : Sp g, ∀ P ∈ cov (siegel g) g, actU (γ * γ') P = actU γ (actU γ' P)) := by
  first | exact @GlobalTheory.SympUnivGroup.group_action | exact GlobalTheory.SympUnivGroup.group_action | (intros; apply GlobalTheory.SympUnivGroup.group_action <;> assumption)
end _root_.GlobalTheory.T
