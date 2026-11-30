-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.superconn_sq_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:33.23791+00:00
-- url     : https://prove2.me/submissions/d1c2a90d-d00a-41af-b32c-26d57fb24e22

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_0b.hex_e8.Thm_GlobalTheory_TorsionForm_FibreSq_differentiableAt_foComm
import Theorems.hex_6d.hex_c9.Thm_GlobalTheory_TorsionForm_FibreSq_foComm_anticomm
import Theorems.hex_15.hex_e3.Thm_GlobalTheory_TorsionForm_FibreSq_commOp_eq
import Theorems.hex_87.hex_00.Thm_GlobalTheory_TorsionForm_FibreSq_superconn_eq
import Theorems.hex_cf.hex_68.Thm_GlobalTheory_TorsionForm_FibreSq_scE_anticomm
import Theorems.hex_3c.hex_1e.Thm_GlobalTheory_TorsionForm_FibreSq_scZ_anticomm
import Theorems.hex_86.hex_3d.Thm_GlobalTheory_TorsionForm_FibreSq_fderiv_vert_eq_zero
import Theorems.hex_f0.hex_b9.Thm_GlobalTheory_TorsionForm_FibreSq_fderiv_fst_eq_zero
import Theorems.hex_17.hex_33.Thm_GlobalTheory_TorsionForm_FibreSq_scV_vert
import Theorems.hex_25.hex_83.Thm_GlobalTheory_TorsionForm_FibreSq_scV_fst
import Theorems.hex_2d.hex_50.Thm_GlobalTheory_TorsionForm_FibreSq_scV_contDiffOn
import Theorems.hex_e1.hex_6d.Thm_GlobalTheory_TorsionForm_FibreSq_scC_contDiffOn
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_FlatSmooth_isOpen_cov
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_7e.hex_cd.Thm_GlobalTheory_TorsionForm_Gauge_superconn_smul
import Theorems.hex_89.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add
import Theorems.hex_9c.hex_74.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_isOpen_cov
import Theorems.hex_0b.hex_ce.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_superconn_contDiffOn
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TorsionForm_superconn_add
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (g n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ)
    (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (ρ : Pt E g → ℂ) (s : Pt E g → Ext (n + n + g)),
    IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) →
    ContDiffOn ℝ ∞ ρ (cov B g) → ContDiffOn ℝ ∞ s (cov B g) → ∀ b ∈ B, (∀ y, ρ (b, y) = 1) → ∀ z,
      superconn τ h β u (fun Q => ρ Q • superconn τ h β u s Q + Gauge.commOp τ β u ρ Q (s Q)) (b, z) =
        superconn τ h β u (superconn τ h β u s) (b, z) := by
  intro E _ _ _ g n B τ h β u ρ s hτ hh hpos hρ hs b hb hρ1 z
  have hU := SuperconnSmooth.isOpen_cov (g := g) hτ
  have hnhds : ∀ y, cov B g ∈ 𝓝 ((b, y) : Pt E g) := fun y => hU.mem_nhds ⟨hb, trivial⟩
  have hdiff : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Pt E g → W},
      ContDiffOn ℝ ∞ f (cov B g) → ∀ y, DifferentiableAt ℝ f (b, y) := fun hf y =>
    (hf.contDiffAt (hnhds y)).differentiableAt (by simp)
  have hBs := hdiff (SuperconnSmooth.superconn_contDiffOn E g n B τ h β u s hτ hh hpos hs) z
  have hdρ : ContDiffOn ℝ ∞ (fderiv ℝ ρ) (cov B g) := hρ.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hc := fun k => hdiff (scC_contDiffOn (n := n) hτ u k) z
  have hv := fun k => hdiff (scV_contDiffOn hτ β k) z
  have hvert : ∀ y (w : Pt E g), w.1 = 0 → fderiv ℝ ρ (b, y) w = 0 := fun y w hw =>
    fderiv_vert_eq_zero hρ1 (hdiff hρ y) hw
  have hφ := differentiableAt_foComm (scC n τ u) (scE n g) (scV τ β) ρ s (b, z) (hdiff hdρ z)
    (hdiff hs z) hc hv
  have key := foComm_anticomm (scC n τ u) (scE n g) (scV τ β) (scZ τ h β u) ρ s (b, z) Sum.isRight
    ((hρ.contDiffAt (hnhds z)).of_le (by norm_cast)) (hdiff hs z) hc hv ?_ ?_ ?_ ?_ ?_ ?_
  · have hρBs : DifferentiableAt ℝ (fun Q => ρ Q • superconn τ h β u s Q) (b, z) :=
      (hdiff hρ z).smul hBs
    simp only [commOp_eq]
    rw [superconn_add τ h β u hρBs hφ, Gauge.superconn_smul E g n τ h β u ρ _ _ (hdiff hρ z) hBs,
      hρ1, one_smul, add_assoc (superconn τ h β u _ _), commOp_eq, superconn_eq τ h β u s,
      superconn_eq τ h β u (fun Q => foComm _ _ _ _ _ _), key, add_zero]
  · rintro (k | k) hk
    · simp at hk
    · obtain ⟨w, hw, e⟩ := scV_vert τ β k
      rw [e]; exact hvert z w hw
  · rintro (j | j) (k | k) hj hk <;> try simp at hj hk
    obtain ⟨w, hw, e⟩ := scV_vert τ β j
    obtain ⟨w', hw', e'⟩ := scV_vert τ β k
    rw [e, e']
    have h1 := ((hdiff hdρ z).hasFDerivAt.clm_apply (hasFDerivAt_const w' (b, z))).fderiv
    have h2 := fderiv_vert_eq_zero (f := fun Q => fderiv ℝ ρ Q w') (fun y => hvert y w' hw')
      ((hdiff hdρ z).clm_apply (differentiableAt_const w')) hw
    rw [h1] at h2
    simpa using h2
  · rintro (⟨i, d, r⟩ | k) hk
    · exact fderiv_const_apply _
    · simp at hk
  · intro k w
    obtain ⟨x, hx⟩ := scV_fst τ β k
    exact hvert z _ (fderiv_fst_eq_zero hx (hv k) w)
  · rintro j (k | k) hk w
    · exact scE_anticomm j k w
    · simp at hk
  · rintro (k | k) hk w
    · exact scZ_anticomm τ h β u _ k w
    · simp at hk
end GlobalTheory.TorsionForm.FibreSq
