-- Prove2me | solution 1 for PositivityTheory.Xgp.c_grad_atlas.local_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:42.775435+00:00
-- url     : https://prove2.me/submissions/528ac205-8dbf-43ef-bccd-a80da1be87a5

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d8.hex_8f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCGradAtlas
import Theorems.hex_64.hex_d9.Thm_PositivityTheory_Xgp_c_grad_atlas_mono_bd
import Theorems.hex_b2.hex_b6.Thm_PositivityTheory_Xgp_c_grad_atlas_isOpen_compl_bdry
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_grad_atlas
namespace PositivityTheory.Xgp.c_grad_atlas
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A B : FinHolAtlas e X) (L : LocPot X)
    (s : X → X → ℂ) (hs : IsSection A L s) (hn : ∀ y, logNormSec L s y ≤ 0) (hAB : A.Compatible B)
    (ph : X → ℝ) (hph : A.SmoothOn (bdry s)ᶜ ph) (j : Fin B.n) (y₀ : Fin e → ℂ) (hy₀ : y₀ ∈ (B.chart j).target)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (V : Set X) (c : ℝ) (hψ : IsCompatChart A ψ) (hV : IsOpen V)
    (hx : (B.chart j).symm y₀ ∈ V) (hVs : V ⊆ ψ.source)
    (hb : ∀ x' ∈ V, x' ∉ bdry s →
      ‖fderiv ℝ (ph ∘ ψ.symm) (ψ x')‖ ≤ c * rW L s x' ^ c * Real.exp (rW L s x' / 2)) :
    ∃ C₅, ∀ᶠ y in 𝓝 y₀, ∀ C, C₅ ≤ C → (B.chart j).symm y ∉ bdry s →
      ‖fderiv ℝ (ph ∘ (B.chart j).symm) y‖ ≤
        C * rW L s ((B.chart j).symm y) ^ C * Real.exp (rW L s ((B.chart j).symm y) / 2) := by
  set φ := B.chart j with hφ
  set τ : (Fin e → ℂ) → (Fin e → ℂ) := ψ ∘ φ.symm with hτ
  have hx₀ψ : φ.symm y₀ ∈ ψ.source := hVs hx
  obtain ⟨k, hk⟩ := A.cover (φ.symm y₀)
  have hτan : AnalyticAt ℂ τ y₀ := by
    have h1 : AnalyticAt ℂ (A.chart k ∘ φ.symm) y₀ := hAB.2 j k y₀ ⟨hy₀, hk⟩
    have h2 : AnalyticAt ℂ (ψ ∘ (A.chart k).symm) ((A.chart k ∘ φ.symm) y₀) := by
      apply (hψ k).1
      refine ⟨(A.chart k).map_source hk, ?_⟩
      simp only [Set.mem_preimage, Function.comp_apply, (A.chart k).left_inv hk]
      exact hx₀ψ
    have h3 := h2.comp h1
    apply h3.congr
    have hnb : φ.symm ⁻¹' (A.chart k).source ∈ 𝓝 y₀ :=
      (φ.continuousAt_symm hy₀).preimage_mem_nhds ((A.chart k).open_source.mem_nhds hk)
    filter_upwards [hnb] with y hy
    simp [hτ, (A.chart k).left_inv hy]
  have hev := hτan.eventually_analyticAt
  have hdc : ContinuousAt (fderiv ℂ τ) y₀ := hτan.fderiv.continuousAt
  set K := ‖fderiv ℂ τ y₀‖ + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hKev : ∀ᶠ y in 𝓝 y₀, ‖fderiv ℂ τ y‖ < K :=
    hdc.norm.eventually (Iio_mem_nhds (by linarith))
  have hW : ∀ᶠ y in 𝓝 y₀, y ∈ φ.target ∧ φ.symm y ∈ V := by
    have h1 : φ.target ∈ 𝓝 y₀ := φ.open_target.mem_nhds hy₀
    have h2 : φ.symm ⁻¹' V ∈ 𝓝 y₀ := (φ.continuousAt_symm hy₀).preimage_mem_nhds (hV.mem_nhds hx)
    filter_upwards [h1, h2] with y a b
    exact ⟨a, b⟩
  refine ⟨max (K * |c|) |c|, ?_⟩
  have hWnhds : ∀ᶠ y in 𝓝 y₀, ∀ᶠ y' in 𝓝 y, y' ∈ φ.target ∧ φ.symm y' ∈ V := hW.eventually_nhds
  filter_upwards [hev, hKev, hW, hWnhds] with y hyan hyK hyW hyW'
  intro C hC hyb
  have hx'V : φ.symm y ∈ V := hyW.2
  have hx'ψ : φ.symm y ∈ ψ.source := hVs hx'V
  have hτy : τ y = ψ (φ.symm y) := rfl
  have hψt : τ y ∈ ψ.target := by
    rw [hτy]
    exact ψ.map_source hx'ψ
  have hψl : ψ.symm (τ y) = φ.symm y := by
    rw [hτy]
    exact ψ.left_inv hx'ψ
  have hgd : DifferentiableAt ℝ (ph ∘ ψ.symm) (τ y) := by
    obtain ⟨k', hk'⟩ := A.cover (φ.symm y)
    have hopen : IsOpen ((A.chart k').target ∩ (A.chart k').symm ⁻¹' (bdry s)ᶜ) :=
      (A.chart k').continuousOn_symm.isOpen_inter_preimage (A.chart k').open_target
        (isOpen_compl_bdry A L s hs)
    have hmem : (A.chart k') (φ.symm y) ∈ (A.chart k').target ∩ (A.chart k').symm ⁻¹' (bdry s)ᶜ := by
      refine ⟨(A.chart k').map_source hk', ?_⟩
      simp only [Set.mem_preimage, (A.chart k').left_inv hk']
      exact hyb
    have hd1 : DifferentiableAt ℝ (ph ∘ (A.chart k').symm) ((A.chart k') (φ.symm y)) :=
      ((hph k').differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
    have hd2 : AnalyticAt ℂ ((A.chart k') ∘ ψ.symm) (τ y) := by
      apply (hψ k').2
      refine ⟨hψt, ?_⟩
      simp only [Set.mem_preimage, hψl]
      exact hk'
    have hd3 : DifferentiableAt ℝ ((ph ∘ (A.chart k').symm) ∘ ((A.chart k') ∘ ψ.symm)) (τ y) := by
      apply DifferentiableAt.comp (τ y)
      · rw [Function.comp_apply, hψl]
        exact hd1
      · exact hd2.differentiableAt.restrictScalars ℝ
    apply hd3.congr_of_eventuallyEq
    have hnb : ψ.symm ⁻¹' (A.chart k').source ∈ 𝓝 (τ y) :=
      (ψ.continuousAt_symm hψt).preimage_mem_nhds
        ((A.chart k').open_source.mem_nhds (by rw [hψl]; exact hk'))
    filter_upwards [hnb] with z hz
    simp [(A.chart k').left_inv hz]
  have hτd : DifferentiableAt ℝ τ y := hyan.differentiableAt.restrictScalars ℝ
  have hfeq : fderiv ℝ (ph ∘ φ.symm) y = fderiv ℝ ((ph ∘ ψ.symm) ∘ τ) y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hyW'] with z hz
    simp [hτ, ψ.left_inv (hVs hz.2)]
  have hchain : fderiv ℝ ((ph ∘ ψ.symm) ∘ τ) y =
      (fderiv ℝ (ph ∘ ψ.symm) (τ y)).comp (fderiv ℝ τ y) := fderiv_comp y hgd hτd
  have hτn : ‖fderiv ℝ τ y‖ ≤ K := by
    rw [(hyan.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact hyK.le
  have hgb : ‖fderiv ℝ (ph ∘ ψ.symm) (τ y)‖ ≤
      c * rW L s (φ.symm y) ^ c * Real.exp (rW L s (φ.symm y) / 2) := hb _ hx'V hyb
  have hr1 : 1 ≤ rW L s (φ.symm y) := by
    have h0 := hn (φ.symm y)
    have he : (1:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ)
      linarith
    show 1 ≤ Real.exp 1 - 2 * logNormSec L s (φ.symm y)
    linarith
  have hm := mono_bd (t := c * rW L s (φ.symm y) ^ c) hr1 hK0 le_rfl
    (le_trans (le_max_left _ _) hC) (le_trans (le_max_right _ _) hC)
  have hE : 0 < Real.exp (rW L s (φ.symm y) / 2) := Real.exp_pos _
  rw [hfeq, hchain]
  calc ‖(fderiv ℝ (ph ∘ ψ.symm) (τ y)).comp (fderiv ℝ τ y)‖
      ≤ ‖fderiv ℝ (ph ∘ ψ.symm) (τ y)‖ * ‖fderiv ℝ τ y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (c * rW L s (φ.symm y) ^ c * Real.exp (rW L s (φ.symm y) / 2)) * K :=
      mul_le_mul hgb hτn (norm_nonneg _) (le_trans (norm_nonneg _) hgb)
    _ = (K * (c * rW L s (φ.symm y) ^ c)) * Real.exp (rW L s (φ.symm y) / 2) := by ring
    _ ≤ (C * rW L s (φ.symm y) ^ C) * Real.exp (rW L s (φ.symm y) / 2) :=
      mul_le_mul_of_nonneg_right hm hE.le
end PositivityTheory.Xgp.c_grad_atlas
