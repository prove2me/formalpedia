-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.curv_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:56:38.870992+00:00
-- url     : https://prove2.me/submissions/a84811be-f88f-4cce-8019-2a323202ca09

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
import Theorems.hex_e9.hex_63.Thm_GlobalTheory_TorsionForm_Gauge_superconn_congr
import Theorems.hex_20.hex_2e.Thm_GlobalTheory_TorsionForm_Gauge_phi_contDiffOn
import Theorems.hex_e0.hex_5a.Thm_GlobalTheory_TorsionForm_Gauge_phi_slice_contDiff
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_23.hex_9a.Thm_GlobalTheory_T_superconnection_contDiffOn
import Theorems.hex_3c.hex_bd.Thm_GlobalTheory_T_superconnection_fibre_gauge
import Theorems.hex_a6.hex_b2.Thm_GlobalTheory_T_superconnection_isometry
import Theorems.hex_f4.hex_f8.Thm_GlobalTheory_T_superconnection_smul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_superconn_congr
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_TorsionForm_superconn_congr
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {h h' : Pt E g → ℝ}
    {φ : Pt E g → ℂ} (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hh0 : ∀ P ∈ cov B g, 0 < h P) (hh' : ContDiffOn ℝ ∞ h' (cov B g))
    (hh'0 : ∀ P ∈ cov B g, 0 < h' P) (hφ : DifferentiableOn ℂ φ (cov B g))
    (hφ0 : ∀ P ∈ cov B g, φ P ≠ 0) (hisom : IsIsometry B h h' φ) (β : Fin n → E) (u : ℝ) {b : E}
    (hb : b ∈ B) {f : (Fin g → ℂ) → Ext (n + n + g)} (hf : ContDiff ℝ ∞ f) (z : Fin g → ℂ) :
    curv τ h' β b u (fun y => φ (b, y) • f y) z = φ (b, z) • curv τ h β b u f z := by
  have hB : IsOpen B := hτ.1
  have hcov : IsOpen (cov B g) := hB.prod isOpen_univ
  have hP : ((b, z) : Pt E g) ∈ cov B g := ⟨hb, trivial⟩
  have hS : ContDiff ℝ ∞ (fun P : Pt E g => f P.2) := hf.comp contDiff_snd
  have hφs : ContDiffOn ℝ ∞ φ (cov B g) := phi_contDiffOn hB hφ
  have hψ : ContDiff ℝ ∞ (fun P : Pt E g => φ (b, P.2)) :=
    (phi_slice_contDiff hB hb hφ).comp contDiff_snd
  have hρ : ContDiffOn ℝ ∞ (fun P : Pt E g => φ (b, P.2) / φ P) (cov B g) :=
    (hψ.contDiffOn.mul (hφs.inv hφ0)).congr fun P _ => by simp [div_eq_mul_inv]
  have hρ1 : ∀ y, (fun P : Pt E g => φ (b, P.2) / φ P) (b, y) = 1 := fun y =>
    div_self (hφ0 _ ⟨hb, trivial⟩)
  have hφS : ContDiffOn ℝ ∞ (fun Q : Pt E g => φ Q • f Q.2) (cov B g) := hφs.smul hS.contDiffOn
  have hdh : ∀ Q ∈ cov B g, DifferentiableAt ℝ h Q := fun Q hQ =>
    (hh.differentiableOn (by simp) Q hQ).differentiableAt (hcov.mem_nhds hQ)
  have e1 : (fun Q : Pt E g => φ (b, Q.2) • f Q.2) =ᶠ[𝓝 (b, z)]
      fun Q => (φ (b, Q.2) / φ Q) • (φ Q • f Q.2) := by
    filter_upwards [hcov.mem_nhds hP] with Q hQ
    rw [smul_smul, div_mul_cancel₀ _ (hφ0 Q hQ)]
  have e2 : superconn τ h' β u (fun Q : Pt E g => φ Q • f Q.2) =ᶠ[𝓝 (b, z)]
      fun Q => φ Q • superconn τ h β u (fun P : Pt E g => f P.2) Q := by
    filter_upwards [hcov.mem_nhds hP] with Q hQ
    exact GlobalTheory.T.superconnection_isometry E g n B τ h h' φ β u _ Q hB hQ hφ hφ0 hh0 (hdh Q hQ) hisom
      ((hS.differentiable (by simp)) Q)
  have hl := GlobalTheory.T.superconnection_fibre_gauge E g n B τ h' β u _ _ hτ hh' hh'0 hρ hφS b hb hρ1 z
  have e3 : superconn τ h' β u (fun Q => (φ (b, Q.2) / φ Q) • (φ Q • f Q.2)) =ᶠ[𝓝 (b, z)]
      fun Q => (φ (b, Q.2) / φ Q) • superconn τ h' β u (fun Q : Pt E g => φ Q • f Q.2) Q +
        commOp τ β u (fun P : Pt E g => φ (b, P.2) / φ P) Q (φ Q • f Q.2) := by
    filter_upwards [hcov.mem_nhds hP] with Q hQ
    exact GlobalTheory.T.superconnection_smul E g n τ h' β u _ _ Q
      ((hρ.differentiableOn (by simp) Q hQ).differentiableAt (hcov.mem_nhds hQ))
      ((hφS.differentiableOn (by simp) Q hQ).differentiableAt (hcov.mem_nhds hQ))
  have hL2 := GlobalTheory.T.superconnection_contDiffOn E g n B τ h β u _ hτ hh hh0 hS.contDiffOn
  unfold curv
  show superconn τ h' β u (superconn τ h' β u fun Q : Pt E g => φ (b, Q.2) • f Q.2) (b, z) = _
  rw [(superconn_congr τ h' β u (superconn_congr τ h' β u e1)).eq_of_nhds,
    (superconn_congr τ h' β u e3).eq_of_nhds, hl, (superconn_congr τ h' β u e2).eq_of_nhds]
  exact GlobalTheory.T.superconnection_isometry E g n B τ h h' φ β u _ _ hB hP hφ hφ0 hh0 (hdh _ hP) hisom
    ((hL2.differentiableOn (by simp) _ hP).differentiableAt (hcov.mem_nhds hP))
end GlobalTheory.TorsionForm.Gauge
