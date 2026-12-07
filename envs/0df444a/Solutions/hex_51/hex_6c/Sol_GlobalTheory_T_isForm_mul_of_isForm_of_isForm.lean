-- Prove2me | solution 1 for GlobalTheory.T.isForm_mul_of_isForm_of_isForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:25:13.419841+00:00
-- url     : https://prove2.me/submissions/f046709a-cdfd-4099-94ec-95cfca31a94e

import Mathlib
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMulStatement
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_CxForm_FormMul_isForm_mul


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
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α β : A.Fld), A.IsForm α → A.IsForm β → A.IsForm (α * β) := by
  first | exact @GlobalTheory.CxForm.FormMul.isForm_mul | exact GlobalTheory.CxForm.FormMul.isForm_mul | (intros; apply GlobalTheory.CxForm.FormMul.isForm_mul <;> assumption)
end _root_.GlobalTheory.T
