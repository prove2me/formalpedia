-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.superconn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:07.964849+00:00
-- url     : https://prove2.me/submissions/59e0072b-1a7c-480c-8bb4-7613a3844cfa

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Theorems.hex_19.hex_02.Thm_GlobalTheory_TorsionForm_Gauge_nablaE_smul
import Theorems.hex_69.hex_92.Thm_GlobalTheory_TorsionForm_Gauge_dbarV_smul
import Theorems.hex_57.hex_66.Thm_GlobalTheory_TorsionForm_Gauge_dbarAdj_smul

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
theorem _root_.solution (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ)
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (ρ : Pt E g → ℂ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g) :
    DifferentiableAt ℝ ρ P → DifferentiableAt ℝ s P →
      superconn τ h β u (fun Q => ρ Q • s Q) P = ρ P • superconn τ h β u s P + commOp τ β u ρ P (s P) := by
  intro hρ hs
  rw [superconn, superconn, commOp, nablaE_smul τ h β hρ hs, dbarV_smul hρ hs, dbarAdj_smul τ h hρ hs]
  module
end GlobalTheory.TorsionForm.Gauge
