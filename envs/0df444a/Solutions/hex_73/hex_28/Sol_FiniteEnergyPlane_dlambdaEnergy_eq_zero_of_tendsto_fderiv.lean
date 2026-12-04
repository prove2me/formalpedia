-- Prove2me | solution 1 for FiniteEnergyPlane.dlambdaEnergy_eq_zero_of_tendsto_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T11:47:40.700231+00:00
-- url     : https://prove2.me/submissions/771ac81e-5a0e-4c11-bbf0-fb1359d9e726

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem dlambdaEnergy_eq_zero_of_tendsto_fderiv_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (U : Set ℂ) (hU : IsOpen U)
    (f : ℕ → ℂ → V n) (w : ℂ → V n)
    (hf : ∀ᶠ k in atTop, ∀ z ∈ U, DifferentiableAt ℝ (f k) z)
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) (hw₀ : ∀ z ∈ U, w z ≠ 0)
    (hlim : ∀ z ∈ U, Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : ∀ z ∈ U, Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z)))
    (hE : Tendsto (fun k => dlambdaEnergy H U (f k)) atTop (𝓝 0)) :
    dlambdaEnergy H U w = 0 := by
  classical
  -- `proj` is `C¹` away from `0` (only smoothness is used, any compatible `J` works)
  have hproj : ContDiffOn ℝ ∞ (proj H) {y : V n | y ≠ 0} := fun y hy =>
    (contDiffAt_aCoord_proj H hH y hy).2.contDiffWithinAt
  have hO : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hPc : ContinuousOn (fderiv ℝ (proj H)) {y : V n | y ≠ 0} :=
    hproj.continuousOn_fderiv_of_isOpen hO (by simp)
  have hPd : ∀ y : V n, y ≠ 0 → DifferentiableAt ℝ (proj H) y := fun y hy =>
    (hproj.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  -- continuity of ω₀
  have hj0 : Continuous (j0 : V n → V n) := by
    refine continuous_pi fun k => ?_
    by_cases h : (k : ℕ) % 2 = 0
    · simp only [j0, h, dif_pos]; fun_prop
    · simp only [j0, h, dif_neg, not_false_eq_true]; fun_prop
  have hom : Continuous (fun p : V n × V n => omega0 p.1 p.2) := by
    unfold omega0 dot
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp (hj0.comp continuous_fst)).mul
        ((continuous_apply k).comp continuous_snd)
  -- pointwise convergence of the dλ-density
  have hdens : ∀ z ∈ U, Tendsto (fun k => ENNReal.ofReal (dlambdaDensity H (f k) z)) atTop
      (𝓝 (ENNReal.ofReal (dlambdaDensity H w z))) := by
    intro z hz
    have hne : ∀ᶠ k in atTop, f k z ≠ 0 :=
      (hlim z hz).eventually (isOpen_ne.mem_nhds (hw₀ z hz))
    have hD : ∀ᶠ k in atTop, fderiv ℝ (fun y => proj H (f k y)) z =
        (fderiv ℝ (proj H) (f k z)).comp (fderiv ℝ (f k) z) := by
      filter_upwards [hne, hf] with k hk hk'
      exact fderiv_comp z (hPd _ hk) (hk' z hz)
    have hDw : fderiv ℝ (fun y => proj H (w y)) z =
        (fderiv ℝ (proj H) (w z)).comp (fderiv ℝ w z) :=
      fderiv_comp z (hPd _ (hw₀ z hz)) (hw z hz)
    have hP : Tendsto (fun k => fderiv ℝ (proj H) (f k z)) atTop
        (𝓝 (fderiv ℝ (proj H) (w z))) :=
      ((hPc (w z) (hw₀ z hz)).continuousAt (hO.mem_nhds (hw₀ z hz))).tendsto.comp (hlim z hz)
    have hcomp : Tendsto (fun k => fderiv ℝ (fun y => proj H (f k y)) z) atTop
        (𝓝 (fderiv ℝ (fun y => proj H (w y)) z)) := by
      rw [hDw]
      refine Tendsto.congr' (hD.mono fun k hk => hk.symm) ?_
      exact (isBoundedBilinearMap_comp.continuous.tendsto _).comp (hP.prodMk_nhds (hdlim z hz))
    have happ : ∀ v : ℂ, Tendsto (fun k => fderiv ℝ (fun y => proj H (f k y)) z v) atTop
        (𝓝 (fderiv ℝ (fun y => proj H (w y)) z v)) := fun v =>
      ((ContinuousLinearMap.apply ℝ (V n) v).continuous.tendsto _).comp hcomp
    have hom' := (hom.tendsto _).comp ((happ 1).prodMk_nhds (happ Complex.I))
    exact (ENNReal.continuous_ofReal.tendsto _).comp hom'
  -- measurability of the densities
  have hmeas : ∀ g : ℂ → V n, Measurable fun z => ENNReal.ofReal (dlambdaDensity H g z) := by
    intro g
    have h1 := measurable_fderiv_apply_const ℝ (fun y => proj H (g y)) (1 : ℂ)
    have h2 := measurable_fderiv_apply_const ℝ (fun y => proj H (g y)) Complex.I
    exact ENNReal.measurable_ofReal.comp (hom.measurable.comp (h1.prodMk h2))
  -- Fatou
  have hle : dlambdaEnergy H U w ≤
      liminf (fun k => dlambdaEnergy H U (f k)) atTop := by
    unfold dlambdaEnergy
    calc ∫⁻ z in U, ENNReal.ofReal (dlambdaDensity H w z)
        ≤ ∫⁻ z in U, liminf (fun k => ENNReal.ofReal (dlambdaDensity H (f k) z)) atTop := by
          refine setLIntegral_mono' hU.measurableSet fun z hz => ?_
          exact le_of_eq (hdens z hz).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ z in U, ENNReal.ofReal (dlambdaDensity H (f k) z)) atTop :=
          lintegral_liminf_le' fun k => (hmeas (f k)).aemeasurable
  rw [hE.liminf_eq] at hle
  exact le_antisymm hle bot_le

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (U : Set ℂ) (hU : IsOpen U)
    (f : ℕ → ℂ → V n) (w : ℂ → V n)
    (hf : ∀ᶠ k in atTop, ∀ z ∈ U, DifferentiableAt ℝ (f k) z)
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) (hw₀ : ∀ z ∈ U, w z ≠ 0)
    (hlim : ∀ z ∈ U, Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : ∀ z ∈ U, Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z)))
    (hE : Tendsto (fun k => dlambdaEnergy H U (f k)) atTop (𝓝 0)) :
    dlambdaEnergy H U w = 0 :=
  dlambdaEnergy_eq_zero_of_tendsto_fderiv_aux H hH U hU f w hf hw hw₀ hlim hdlim hE
