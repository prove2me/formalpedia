-- Prove2me | solution 1 for FiniteEnergyPlane.lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T23:45:13.269806+00:00
-- url     : https://prove2.me/submissions/13d81d55-6623-4761-ae76-92362188c8fb

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_1b.hex_0f.Thm_FiniteEnergyPlane_norm_fderiv_sq_le_mul_energyDensity_of_isCompact
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace ENMain

open FiniteEnergyPlane
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

theorem en_logistic_hasDerivAt (s : ℝ) :
    HasDerivAt (fun s : ℝ => (1 + Real.exp (-s))⁻¹)
      (Real.exp (-s) / (1 + Real.exp (-s)) ^ 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (-Real.exp (-s)) s := by
    have := ((hasDerivAt_neg s).exp).const_add 1
    simpa using this
  have h2 := h1.inv (by positivity)
  rw [neg_neg] at h2
  exact h2

theorem en_logistic_admissible : Admissible (fun s : ℝ => (1 + Real.exp (-s))⁻¹) := by
  refine ⟨?_, ?_, fun s => ⟨by positivity, ?_⟩⟩
  · exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv
      (fun s => by have := Real.exp_pos (-s); simp only [Function.comp]; linarith)
  · intro a b hab
    simp only
    apply inv_anti₀ (by positivity)
    have : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    linarith
  · apply inv_le_one_of_one_le₀
    have := Real.exp_pos (-s); linarith

theorem en_logistic_bounds {A s : ℝ} (hs : |s| ≤ A) :
    Real.exp (-A) / (1 + Real.exp A) ^ 2 ≤
        deriv (fun s : ℝ => (1 + Real.exp (-s))⁻¹) s ∧
      Real.exp (-A) / (1 + Real.exp A) ^ 2 ≤ (1 + Real.exp (-s))⁻¹ := by
  rw [(en_logistic_hasDerivAt s).deriv]
  have hA : 0 ≤ A := (abs_nonneg s).trans hs
  rw [abs_le] at hs
  have h1 : Real.exp (-A) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-s) ≤ Real.exp A := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-A) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hp1 := Real.exp_pos (-A)
  have hp2 := Real.exp_pos (-s)
  have hp3 := Real.exp_pos A
  constructor
  · apply div_le_div₀ hp2.le h1 (by positivity)
    have : 1 + Real.exp (-s) ≤ 1 + Real.exp A := by linarith
    gcongr
  · rw [div_le_iff₀ (by positivity)]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul h3 (show 1 + Real.exp (-s) ≤ (1 + Real.exp A) ^ 2 by nlinarith)
      (by positivity) (by norm_num)]


theorem en_main {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (Q : Set (V n)) (hQ : IsCompact Q) (hQ₀ : (0 : V n) ∉ Q)
    (u : ℂ → V n) (hmaps : Set.MapsTo u U Q)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) (hE : energy H U u < ⊤) :
    ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ := by
  have hQO : Q ⊆ {y | y ≠ 0} := fun y hy h => hQ₀ (h ▸ hy)
  obtain ⟨A, hA⟩ := hQ.exists_bound_of_continuousOn
    ((jtilde_isAlmostComplexOn H hH J hJ).2.2.1.continuousOn.mono hQO)
  set σ : ℝ → ℝ := fun s => (1 + Real.exp (-s))⁻¹ with hσ
  set c₀ : ℝ := Real.exp (-A) / (1 + Real.exp A) ^ 2 with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_sq_le_mul_energyDensity_of_isCompact H hH J hJ Q hQ hQ₀ c₀ hc₀
  have hpt : ∀ z ∈ U, ‖fderiv ℝ u z‖ ^ 2 ≤ C * energyDensity H σ u z := by
    intro z hz
    have hb := en_logistic_bounds (A := A) (s := aCoord H (u z))
      (by simpa [Real.norm_eq_abs] using hA _ (hmaps hz))
    exact hC u z σ (hhol z hz).1 (hhol z hz).2 (hmaps hz) hb.1 hb.2
  have hEσ : ∫⁻ z in U, ENNReal.ofReal (energyDensity H σ u z) ≤ energy H U u :=
    le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
      ∫⁻ z in U, ENNReal.ofReal (energyDensity H φ u z)) σ en_logistic_admissible
  calc ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)
      ≤ ∫⁻ z in U, ENNReal.ofReal C * ENNReal.ofReal (energyDensity H σ u z) := by
        refine setLIntegral_mono' hU.measurableSet fun z hz => ?_
        rw [← ENNReal.ofReal_mul hC0]
        exact ENNReal.ofReal_le_ofReal (hpt z hz)
    _ = ENNReal.ofReal C * ∫⁻ z in U, ENNReal.ofReal (energyDensity H σ u z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hEσ.trans_lt hE)

end ENMain

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (Q : Set (V n)) (hQ : IsCompact Q) (hQ₀ : (0 : V n) ∉ Q)
    (u : ℂ → V n) (hmaps : Set.MapsTo u U Q)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) (hE : energy H U u < ⊤) :
    ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ :=
  ENMain.en_main H hH J hJ U hU Q hQ hQ₀ u hmaps hhol hE
