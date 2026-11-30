-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.dbarV_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:33.175717+00:00
-- url     : https://prove2.me/submissions/4f5d917d-b784-4511-b7ca-0d3ab7f25863

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Theorems.hex_87.hex_10.Thm_GlobalTheory_TorsionForm_Gauge_d01_smul
import Theorems.hex_6e.hex_1f.Thm_GlobalTheory_TorsionForm_Gauge_wedge_add
import Theorems.hex_c3.hex_b1.Thm_GlobalTheory_TorsionForm_Gauge_wedge_smul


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
theorem _root_.solution {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) :
    dbarV (fun Q => ρ Q • s Q) P = ρ P • dbarV s P +
      ∑ a, d01 ρ P (vert E a) • wedge (dzb n a) (s P) := by
  simp only [dbarV, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [d01_smul hρ hs, wedge_add, wedge_smul, wedge_smul]
end GlobalTheory.TorsionForm.Gauge
