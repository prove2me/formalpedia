-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.superconn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:14:45.543348+00:00
-- url     : https://prove2.me/submissions/c4afb202-9114-4551-9e0b-ebd65c54b25d

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvFinsetSumOfDiff
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_TorsionForm_Pullback_connForm_zero
import Theorems.hex_f2.hex_ec.Thm_GlobalTheory_TorsionForm_Pullback_contr_zero
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_TorsionForm_Pullback_wedge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (P : Pt E g) : superconn τ h β u (fun _ => (0 : Ext (n + n + g))) P = 0 := by
  simp [superconn, nablaE, dbarV, dbarAdj, pointDifference, d10, d01, Pullback.connForm_zero,
    Pullback.contr_zero, Pullback.wedge_zero]
end GlobalTheory.TorsionForm.OneVec
