-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.chart_C2_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:32:23.249169+00:00
-- url     : https://prove2.me/submissions/46cff044-5471-4cab-a310-9c286a39c6c4

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
import Theorems.hex_20.hex_58.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_fderiv_fderiv_comp_eq_1d39da5f24e1
import Theorems.hex_aa.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_63.hex_a7.Thm_ReciprocityTheory_AnForm_P_chartBall_isOpen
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
theorem _root_.solution (A B : FinHolAtlas e X) (hAB : A.Compatible B) (jA : Fin A.n) (j : Fin B.n)
    (s : X → X → ℂ) (ph : X → ℝ) (hbd : IsClosed (bdry s)) (hph : A.SmoothOn (bdry s)ᶜ ph)
    {W' : Set X} (hW' : IsOpen W') (hWb : W' ⊆ chartBall B j (5 / 4)) (hWc : W' ⊆ (bdry s)ᶜ)
    (f : ℝ → X → ℝ) (hfs : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.SmoothOn (chartBall B j (5 / 4)) (f t))
    (hconv : ∀ K' ⊆ ball (0 : Fin e → ℂ) (5 / 4) ∩ (B.chart j).symm ⁻¹' (bdry s)ᶜ, IsCompact K' →
      TendstoUniformlyOn (fun t => f t ∘ (B.chart j).symm) (ph ∘ (B.chart j).symm) (𝓝[>] 0) K' ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (f t ∘ (B.chart j).symm))
        (fderiv ℝ (ph ∘ (B.chart j).symm)) (𝓝[>] 0) K' ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (f t ∘ (B.chart j).symm)))
        (fderiv ℝ (fderiv ℝ (ph ∘ (B.chart j).symm))) (𝓝[>] 0) K' ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ K',
        ‖fderiv ℝ (f t ∘ (B.chart j).symm) z - fderiv ℝ (ph ∘ (B.chart j).symm) z‖ ≤ M * t)
    {N : Set (Fin e → ℂ)} (hNc : IsCompact N)
    (hN : N ⊆ (A.chart jA).target ∩ (A.chart jA).symm ⁻¹' W') :
    TendstoC2On (fun t => f t ∘ (A.chart jA).symm) (ph ∘ (A.chart jA).symm) N ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ N,
        ‖fderiv ℝ (f t ∘ (A.chart jA).symm) z - fderiv ℝ (ph ∘ (A.chart jA).symm) z‖ ≤ M * t := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by
    first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | simp | exact WithTop.coe_le_coe.2 le_top
  set W := (A.chart jA).target ∩ (A.chart jA).symm ⁻¹' W' with hWdef
  have hWo : IsOpen W := (A.chart jA).isOpen_inter_preimage_symm hW'
  set U := ball (0 : Fin e → ℂ) (5 / 4) ∩
    ((B.chart j).target ∩ (B.chart j).symm ⁻¹' (bdry s)ᶜ) with hUdef
  have hUo : IsOpen U :=
    isOpen_ball.inter ((B.chart j).isOpen_inter_preimage_symm hbd.isOpen_compl)
  set τ := B.chart j ∘ (A.chart jA).symm with hτdef
  have hτ : ∀ y ∈ W, ContDiffAt ℝ 2 τ y := by
    intro y hy
    have ha : AnalyticAt ℂ τ y := hAB.1 jA j y ⟨hy.1, (hWb hy.2).1⟩
    have hR : AnalyticAt ℝ τ y := ha.restrictScalars
    exact hR.contDiffAt
  have hleft : ∀ y ∈ W, (B.chart j).symm (τ y) = (A.chart jA).symm y := fun y hy =>
    (B.chart j).left_inv (hWb hy.2).1
  have hWU : Set.MapsTo τ W U := by
    intro y hy
    refine ⟨(hWb hy.2).2, (B.chart j).map_source (hWb hy.2).1, ?_⟩
    show (B.chart j).symm (τ y) ∈ (bdry s)ᶜ
    rw [hleft y hy]
    exact hWc hy.2
  have hΦ : ∀ z ∈ U, ContDiffAt ℝ 2 (ph ∘ (B.chart j).symm) z := by
    intro z hz
    exact (((smoothOn_of_compatible hAB hbd.isOpen_compl hph) j).contDiffAt
      (((B.chart j).isOpen_inter_preimage_symm hbd.isOpen_compl).mem_nhds hz.2)).of_le h2
  have hG : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ U, ContDiffAt ℝ 2 (f t ∘ (B.chart j).symm) z := by
    filter_upwards [hfs] with t ht z hz
    have hz' : z ∈ (B.chart j).target ∩ (B.chart j).symm ⁻¹' chartBall B j (5 / 4) := by
      refine ⟨hz.2.1, (B.chart j).map_target hz.2.1, ?_⟩
      show B.chart j ((B.chart j).symm z) ∈ ball (0 : Fin e → ℂ) (5 / 4)
      rw [(B.chart j).right_inv hz.2.1]
      exact hz.1
    exact (((smoothOn_of_compatible hAB (chartBall_isOpen B j _) ht) j).contDiffAt
      (((B.chart j).isOpen_inter_preimage_symm (chartBall_isOpen B j _)).mem_nhds hz')).of_le h2
  have hF : ∀ t, ∀ y ∈ W, (f t ∘ (A.chart jA).symm) y = (f t ∘ (B.chart j).symm) (τ y) := by
    intro t y hy
    simp only [Function.comp_apply]
    rw [hleft y hy]
  have hΨ : ∀ y ∈ W, (ph ∘ (A.chart jA).symm) y = (ph ∘ (B.chart j).symm) (τ y) := by
    intro y hy
    simp only [Function.comp_apply]
    rw [hleft y hy]
  have hτN : IsCompact (τ '' N) :=
    hNc.image_of_continuousOn fun y hy => (hτ y (hN hy)).continuousAt.continuousWithinAt
  have hτU : τ '' N ⊆ ball (0 : Fin e → ℂ) (5 / 4) ∩ (B.chart j).symm ⁻¹' (bdry s)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    have := hWU (hN hy)
    exact ⟨this.1, this.2.2⟩
  obtain ⟨c0, c1, c2, M, hM⟩ := hconv _ hτU hτN
  refine ⟨GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback.local_c2_convergence_pullback hWo hτ hWU hG hΦ hF hΨ hNc hN
    c0 c1 c2, ?_⟩
  have hτc : ContDiffOn ℝ 2 τ W := fun y hy => (hτ y hy).contDiffWithinAt
  have hD1 : ContinuousOn (fderiv ℝ τ) W := hτc.continuousOn_fderiv_of_isOpen hWo (by norm_num)
  obtain ⟨M1, hM1⟩ := hNc.exists_bound_of_continuousOn (hD1.mono hN)
  refine ⟨M * M1, ?_⟩
  filter_upwards [hM, hG] with t ht hGt z hz
  have e1 := (GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback.fderiv_fderiv_comp_eq hWo hτ hWU hGt
    (hF t) (hN hz)).1
  have e2 := (GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback.fderiv_fderiv_comp_eq hWo hτ hWU hΦ
    hΨ (hN hz)).1
  rw [e1, e2, ← ContinuousLinearMap.sub_comp]
  have h3 := ht (τ z) (Set.mem_image_of_mem τ hz)
  have h4 := hM1 z hz
  calc _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M * t) * M1 := mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3)
    _ = M * M1 * t := by ring
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
