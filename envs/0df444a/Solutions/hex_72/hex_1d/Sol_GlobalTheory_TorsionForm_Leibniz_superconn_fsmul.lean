-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.superconn_fsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:11:45.419404+00:00
-- url     : https://prove2.me/submissions/d2556160-71f4-4d1e-8ffb-bf9d44cdcc59

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_3c.hex_d0.Thm_GlobalTheory_TorsionForm_Leibniz_nablaE_fsmul
import Theorems.hex_39.hex_2e.Thm_GlobalTheory_TorsionForm_Leibniz_dbarV_fsmul
import Theorems.hex_17.hex_0e.Thm_GlobalTheory_TorsionForm_Leibniz_dbarAdj_fsmul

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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
  GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (u : ℝ) (ψ : E → ℂ) (r : Pt E g → Ext (n + n + g)) (P : Pt E g)
    (hψ : DifferentiableAt ℝ ψ P.1) (hr : DifferentiableAt ℝ r P) :
    superconn τ h β u (fun Q => ψ Q.1 • r Q) P = ψ P.1 • superconn τ h β u r P + dBase β ψ P.1 (r P) := by
  simp only [superconn, nablaE_fsmul τ h β hψ hr, dbarV_fsmul hψ hr, dbarAdj_fsmul τ h hψ hr,
    smul_add, smul_comm (ψ P.1) (Real.sqrt u : ℂ)]
  abel
end GlobalTheory.TorsionForm.Leibniz
