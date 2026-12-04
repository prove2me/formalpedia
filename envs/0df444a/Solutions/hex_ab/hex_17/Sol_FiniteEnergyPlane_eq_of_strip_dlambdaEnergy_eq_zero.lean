-- Prove2me | solution 1 for FiniteEnergyPlane.eq_of_strip_dlambdaEnergy_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T11:47:41.986616+00:00
-- url     : https://prove2.me/submissions/5a6a62d6-f794-4d5f-8de7-475b3326200a

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_cb.hex_d3.Thm_FiniteEnergyPlane_energyDensity_nonneg_of_isJHolomorphicOn
import Theorems.hex_a2.hex_c6.Thm_FiniteEnergyPlane_laplacian_aCoord_eq_dlambdaDensity
import Theorems.hex_f8.hex_f3.Thm_FiniteEnergyPlane_fderiv_eq_zero_of_dlambdaDensity_eq_zero
import Theorems.hex_9a.hex_14.Thm_FiniteEnergyPlane_eq_zero_of_harmonicOnNhd_strip
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.MeanValue



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem eq_of_strip_dlambdaEnergy_eq_zero_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hw₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w)
    (hS : ∀ x : ℝ, w x ∈ energySurface H ∧ w (x + π * Complex.I) ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → z₁.im ≤ π → 0 ≤ z₂.im → z₂.im ≤ π → w z₁ = w z₂ := by
  set K := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} with hK
  set U := {z : ℂ | 0 < z.im ∧ z.im < π} with hU
  have hUeq : U = Complex.im ⁻¹' Ioo 0 π := rfl
  have hKeq : K = Complex.im ⁻¹' Icc 0 π := rfl
  have hUo : IsOpen U := by rw [hUeq]; exact isOpen_Ioo.preimage Complex.continuous_im
  have hUK : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  obtain ⟨-, hPc, hAc, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hwU : ContDiffOn ℝ ∞ w U := hw.mono hUK
  have hw0U : ∀ z ∈ U, w z ≠ 0 := fun z hz => hw₀ z hz.1.le hz.2.le
  have hw0K : ∀ z ∈ K, w z ≠ 0 := fun z hz => hw₀ z hz.1 hz.2
  have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
    ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have hnnD : ∀ z ∈ U, 0 ≤ dlambdaDensity H w z := fun z hz =>
    (energyDensity_nonneg_of_isJHolomorphicOn H hH J hJ U w hw0U hhol _ hadm hz).2
  set a : ℂ → ℝ := fun z => aCoord H (w z) with ha
  set ψ : ℂ → V n := fun z => proj H (w z) with hψ
  have haK : ContDiffOn ℝ ∞ a K := hAc.comp hw (fun z hz => hw0K z hz)
  have hψU : ContDiffOn ℝ ∞ ψ U := hPc.comp hwU (fun z hz => hw0U z hz)
  -- the dλ-density vanishes on U
  have hfc : ContinuousOn (fderiv ℝ ψ) U := hψU.continuousOn_fderiv_of_isOpen hUo (by simp)
  have hdsc : ContinuousOn (fun z => ds ψ z) U := hfc.clm_apply continuousOn_const
  have hdtc : ContinuousOn (fun z => dt ψ z) U := hfc.clm_apply continuousOn_const
  have hcont : ContinuousOn (fun z => dlambdaDensity H w z) U := by
    simp only [dlambdaDensity, omega0, dot]
    apply continuousOn_finset_sum
    intro k _
    apply ContinuousOn.mul
    · simp only [j0]
      split_ifs
      · exact ((continuous_apply _).comp_continuousOn hdsc).neg
      · exact (continuous_apply _).comp_continuousOn hdsc
    · exact (continuous_apply _).comp_continuousOn hdtc
  have hd0 : ∀ z ∈ U, dlambdaDensity H w z = 0 := by
    have hc2 : ContinuousOn (fun z => ENNReal.ofReal (dlambdaDensity H w z)) U :=
      ENNReal.continuous_ofReal.comp_continuousOn hcont
    have hae : (fun z => ENNReal.ofReal (dlambdaDensity H w z)) =ᵐ[volume.restrict U] 0 :=
      (lintegral_eq_zero_iff' (hc2.aemeasurable hUo.measurableSet)).1 hzero
    have heq := Measure.eqOn_open_of_ae_eq hae hUo hc2 continuousOn_const
    intro z hz
    have h1 : ENNReal.ofReal (dlambdaDensity H w z) = 0 := heq hz
    rw [ENNReal.ofReal_eq_zero] at h1
    exact le_antisymm h1 (hnnD z hz)
  -- a is harmonic on U
  obtain ⟨-, hlap⟩ := laplacian_aCoord_eq_dlambdaDensity H hH J hJ U hUo w hwU hw0U hhol
  have hharm : InnerProductSpace.HarmonicOnNhd a U := by
    intro z hz
    refine ⟨((haK.mono hUK).contDiffAt (hUo.mem_nhds hz)).of_le
      (WithTop.coe_le_coe.2 le_top), ?_⟩
    filter_upwards [hUo.mem_nhds hz] with y hy
    rw [hlap y hy, hd0 y hy]
    rfl
  -- a vanishes on both edges
  have hscale : ∀ y : V n, y ≠ 0 → H y = 1 → scaleToS H y = 1 := by
    intro y hy0 hy
    unfold scaleToS
    split_ifs with h
    · exact (hH.2.1 y hy0).unique (Classical.choose_spec h) ⟨one_pos, by simpa using hy⟩
    · rfl
  have h0 : ∀ x : ℝ, a x = 0 ∧ a (x + π * Complex.I) = 0 := by
    intro x
    constructor
    · simp only [ha, aCoord]
      rw [hscale _ (hw₀ x (by simp) (by simp [Real.pi_pos.le])) (hS x).1]
      simp
    · simp only [ha, aCoord]
      rw [hscale _ (hw₀ _ (by simp [Real.pi_pos.le]) (by simp)) (hS x).2]
      simp
  have hCa : ∀ z : ℂ, 0 < z.im → z.im < π → ‖fderiv ℝ a z‖ ≤ C := by
    intro z hz hz'
    have h1 := hgrad z hz hz'
    unfold gradNorm at h1
    have h2 := norm_nonneg (fderiv ℝ (fun z => proj H (w z)) z)
    linarith
  have hazero := eq_zero_of_harmonicOnNhd_strip a (haK.of_le (by simp)) hharm h0 C hCa
  have hDa : ∀ z ∈ U, fderiv ℝ a z = 0 := by
    intro z hz
    have heq : a =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hUo.mem_nhds hz] with y hy
      exact hazero y hy.1.le hy.2.le
    rw [heq.fderiv_eq]
    simp
  -- w is constant on U, hence on K
  have hDu : ∀ z ∈ U, fderiv ℝ w z = 0 := fun z hz =>
    fderiv_eq_zero_of_dlambdaDensity_eq_zero H hH J hJ w z (hhol z hz).1 (hw0U z hz) (hhol z hz).2
      (hDa z hz) (hd0 z hz)
  have hcU0 : (Complex.I : ℂ) * (π / 2 : ℝ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp [Real.pi_pos] <;> linarith [Real.pi_pos]
  have hUc : Convex ℝ U := by
    rw [hUeq]; exact (convex_Ioo 0 π).is_linear_preimage Complex.imLm.isLinear
  have hcU : ∀ z ∈ U, w z = w (Complex.I * (π / 2 : ℝ)) := fun z hz =>
    IsOpen.is_const_of_fderiv_eq_zero hUo hUc.isPreconnected
      (hwU.differentiableOn (by simp)) (fun z hz => hDu z hz) hz hcU0
  have hcl : K ⊆ closure U := by
    rw [hUeq, Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne]
    intro z hz
    exact hz
  have heq : EqOn w (fun _ => w (Complex.I * (π / 2 : ℝ))) K :=
    Set.EqOn.of_subset_closure (s := U) hcU hw.continuousOn continuousOn_const hUK hcl
  intro z₁ z₂ h₁ h₁' h₂ h₂'
  rw [heq ⟨h₁, h₁'⟩, heq ⟨h₂, h₂'⟩]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hw₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w)
    (hS : ∀ x : ℝ, w x ∈ energySurface H ∧ w (x + π * Complex.I) ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → z₁.im ≤ π → 0 ≤ z₂.im → z₂.im ≤ π → w z₁ = w z₂ :=
  eq_of_strip_dlambdaEnergy_eq_zero_aux H hH J hJ w hw hw₀ hhol hS C hgrad hzero
