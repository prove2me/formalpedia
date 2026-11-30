-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.superconn_const_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:48:23.554484+00:00
-- url     : https://prove2.me/submissions/aac24456-c7e2-42d3-95cf-72be7ee3d258

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_09.hex_c3.Thm_GlobalTheory_TorsionForm_Gauge_connForm_smul
import Theorems.hex_14.hex_14.Thm_GlobalTheory_TorsionForm_Gauge_contr_add
import Theorems.hex_00.hex_cc.Thm_GlobalTheory_TorsionForm_Gauge_contr_smul
import Theorems.hex_6e.hex_1f.Thm_GlobalTheory_TorsionForm_Gauge_wedge_add
import Theorems.hex_c3.hex_b1.Thm_GlobalTheory_TorsionForm_Gauge_wedge_smul
import Theorems.hex_ba.hex_a4.Thm_GlobalTheory_TorsionForm_Pullback_contr_add
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_wedge_add
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_TorsionForm_Pullback_wedge_smul
import Theorems.hex_49.hex_86.Thm_GlobalTheory_TorsionForm_connForm_smul
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm.Gauge
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (u : ℝ) {s : Pt E g → Ext (n + n + g)} {P : Pt E g} (hs : DifferentiableAt ℝ s P) (c : ℂ) :
    superconn τ h β u (fun Q => c • s Q) P = c • superconn τ h β u s P := by
  have hd : fderiv ℝ (fun Q => c • s Q) P = c • fderiv ℝ s P := fderiv_const_smul hs c
  have h10 : ∀ v, d10 (fun Q => c • s Q) P v = c • d10 s P v := fun v => by
    simp only [d10, hd, ContinuousLinearMap.smul_apply]; module
  have h01 : ∀ v, d01 (fun Q => c • s Q) P v = c • d01 s P v := fun v => by
    simp only [d01, hd, ContinuousLinearMap.smul_apply]; module
  simp only [superconn, nablaE, pointDifference, dbarV, dbarAdj, h10, h01, connForm_smul, wedge_smul,
    contr_smul, Finset.smul_sum, smul_add, smul_neg, smul_comm c, ← wedge_smul, ← contr_smul,
    wedge_add, contr_add]
end GlobalTheory.TorsionForm.Gauge
