-- Prove2me | solution 1 for P2M_GlobalTheory_T_isForm_dbar__ac7aac1baf74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:43:28.234153+00:00
-- url     : https://prove2.me/submissions/cd33e5c2-18e1-4446-ac03-ef3065c3b534

import Mathlib
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbar
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbarStatement
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_CxForm_isForm_dbar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α : A.Fld), A.IsForm α → A.IsForm (A.dbar α) := by
  first | exact @GlobalTheory.CxForm.isForm_dbar | exact GlobalTheory.CxForm.isForm_dbar | (intros; apply GlobalTheory.CxForm.isForm_dbar <;> assumption)
end _root_.GlobalTheory.T
