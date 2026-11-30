-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.dbarAdj_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:31.62456+00:00
-- url     : https://prove2.me/submissions/0776df7d-40b5-49d1-a130-556ce72d74c0

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Theorems.hex_89.hex_7d.Thm_GlobalTheory_TorsionForm_Gauge_connection_smul
import Theorems.hex_14.hex_14.Thm_GlobalTheory_TorsionForm_Gauge_contr_add
import Theorems.hex_00.hex_cc.Thm_GlobalTheory_TorsionForm_Gauge_contr_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
    {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) :
    dbarAdj τ h (fun Q => ρ Q • s Q) P = ρ P • dbarAdj τ h s P -
      ∑ a, ∑ c, (2 * imPart τ P.1 a c * d10 ρ P (vert E a)) • contr (dzb n c) (s P) := by
  simp only [dbarAdj, smul_neg, sub_eq_add_neg, ← neg_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [connection_smul h hρ hs, contr_add, contr_smul, contr_smul]
  simp only [smul_add, smul_smul]
  congr 2; ring
end GlobalTheory.TorsionForm.Gauge
