-- Prove2me | solution 1 for P2M_GlobalTheory_T_del_mul_of_del_eq_zero__0c84b6fa566c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:31:58.788479+00:00
-- url     : https://prove2.me/submissions/ac9ea043-79f9-4fb1-bb0e-20a87d5bb003

import Mathlib
import Definitions.hex_76.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelMulOfDelEqZero
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_53.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelMulOfDelEqZeroStatement
import Theorems.hex_52.hex_82.Thm_GlobalTheory_CxForm_DelClosed_del_mul_of_del_eq_zero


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
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α β : A.Fld), A.IsForm α → A.IsForm β → A.del β = 0 → A.del (α * β) = A.del α * β := by
  first | exact @GlobalTheory.CxForm.DelClosed.del_mul_of_del_eq_zero | exact GlobalTheory.CxForm.DelClosed.del_mul_of_del_eq_zero | (intros; apply GlobalTheory.CxForm.DelClosed.del_mul_of_del_eq_zero <;> assumption)
end _root_.GlobalTheory.T
