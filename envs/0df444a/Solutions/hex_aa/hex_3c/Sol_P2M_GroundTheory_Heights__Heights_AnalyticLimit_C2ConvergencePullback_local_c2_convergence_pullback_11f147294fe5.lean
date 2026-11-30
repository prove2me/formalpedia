-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:52.451585+00:00
-- url     : https://prove2.me/submissions/ae858569-4939-4d28-bb66-106b6cb38f4e

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Theorems.hex_6c.hex_25.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoUniformlyOn_bilin_65123b11e572
import Theorems.hex_23.hex_73.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoUniformlyOn_bilin__feab5aea0e19
import Theorems.hex_20.hex_58.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_fderiv_fderiv_comp_eq_1d39da5f24e1
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
theorem _root_.solution {ι : Type*} {p : Filter ι} {W : Set X} (hW : IsOpen W) {τ : X → Y}
    (hτ : ∀ y ∈ W, ContDiffAt ℝ 2 τ y) {U : Set Y} (hWU : MapsTo τ W U)
    {G : ι → Y → ℝ} {Φ : Y → ℝ} (hG : ∀ᶠ t in p, ∀ z ∈ U, ContDiffAt ℝ 2 (G t) z)
    (hΦ : ∀ z ∈ U, ContDiffAt ℝ 2 Φ z) {F : ι → X → ℝ} {Ψ : X → ℝ}
    (hF : ∀ t, ∀ y ∈ W, F t y = G t (τ y)) (hΨ : ∀ y ∈ W, Ψ y = Φ (τ y))
    {K : Set X} (hK : IsCompact K) (hKW : K ⊆ W)
    (h0 : TendstoUniformlyOn G Φ p (τ '' K))
    (h1 : TendstoUniformlyOn (fun t => fderiv ℝ (G t)) (fderiv ℝ Φ) p (τ '' K))
    (h2 : TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (G t))) (fderiv ℝ (fderiv ℝ Φ)) p
      (τ '' K)) :
    TendstoUniformlyOn F Ψ p K ∧ TendstoUniformlyOn (fun t => fderiv ℝ (F t)) (fderiv ℝ Ψ) p K ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (F t))) (fderiv ℝ (fderiv ℝ Ψ)) p K := by
  have hsub : K ⊆ τ ⁻¹' (τ '' K) := subset_preimage_image τ K
  have c0 := (h0.comp τ).mono hsub
  have c1 := (h1.comp τ).mono hsub
  have c2 := (h2.comp τ).mono hsub
  have hτc : ContDiffOn ℝ 2 τ W := fun y hy => (hτ y hy).contDiffWithinAt
  have hD1 : ContinuousOn (fderiv ℝ τ) W := hτc.continuousOn_fderiv_of_isOpen hW (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ τ)) W :=
    (hτc.fderiv_of_isOpen hW (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hD1.mono hKW)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ τ)) (by exact hD2.mono hKW)
  have hP : ∀ y ∈ K, ‖(compL ℝ X Y ℝ).flip (fderiv ℝ τ y)‖ ≤ ‖(compL ℝ X Y ℝ).flip‖ * M1 :=
    fun y hy => ((compL ℝ X Y ℝ).flip.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM1 y hy) (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · refine (c0.congr ?_).congr_right ?_
    · exact Eventually.of_forall fun t y hy => (hF t y (hKW hy)).symm
    · exact fun y hy => (hΨ y (hKW hy)).symm
  · have hA := tendstoUniformlyOn_bilin (compL ℝ X Y ℝ) c1 (fderiv ℝ τ) M1 hM1
    refine (hA.congr ?_).congr_right ?_
    · filter_upwards [hG] with t ht y hy
      rw [(fderiv_fderiv_comp_eq hW hτ hWU ht (hF t) (hKW hy)).1]
      simp only [Function.comp_apply, compL_apply]
    · intro y hy
      rw [(fderiv_fderiv_comp_eq hW hτ hWU hΦ hΨ (hKW hy)).1]
      simp only [Function.comp_apply, compL_apply]
  · have hA := tendstoUniformlyOn_bilin (R := X →L[ℝ] X →L[ℝ] ℝ)
      (by exact (compL ℝ X (X →L[ℝ] Y) (X →L[ℝ] ℝ)).comp (compL ℝ X Y ℝ)) c1 (fderiv ℝ (fderiv ℝ τ)) M2 hM2
    have hI := tendstoUniformlyOn_bilin (P := Y →L[ℝ] Y →L[ℝ] ℝ) (Q := X →L[ℝ] Y)
      (R := X →L[ℝ] Y →L[ℝ] ℝ) (by exact compL ℝ X Y (Y →L[ℝ] ℝ)) (by exact c2) (fderiv ℝ τ) M1 hM1
    have hB := tendstoUniformlyOn_bilin' (P := X →L[ℝ] Y →L[ℝ] ℝ)
      (Q := (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)) (R := X →L[ℝ] X →L[ℝ] ℝ)
      (by exact compL ℝ X (Y →L[ℝ] ℝ) (X →L[ℝ] ℝ)) (by exact hI)
      (fun y => (compL ℝ X Y ℝ).flip (fderiv ℝ τ y)) _ (by exact hP)
    refine ((hA.add hB).congr ?_).congr_right ?_
    · filter_upwards [hG] with t ht y hy
      rw [(fderiv_fderiv_comp_eq hW hτ hWU ht (hF t) (hKW hy)).2]
      simp only [Pi.add_apply, Function.comp_apply, compL_apply, ContinuousLinearMap.comp_apply]
    · intro y hy
      rw [(fderiv_fderiv_comp_eq hW hτ hWU hΦ hΨ (hKW hy)).2]
      simp only [Pi.add_apply, Function.comp_apply, compL_apply, ContinuousLinearMap.comp_apply]
end GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
