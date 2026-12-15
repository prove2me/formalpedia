-- Prove2me | solution 1 for QiFixedDesign.Concentration.lemma_6
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:34:31.129022+00:00
-- url     : https://prove2.me/submissions/9aa7fa7b-e79c-4025-8ede-6622169819f0

import Mathlib
import Definitions.hex_69.hex_7a.Def_QiFixedDesign_Concentration_ResidualLaw
import Definitions.hex_27.hex_23.Def_QiFixedDesign_Concentration_Radii
import Definitions.hex_23.hex_0c.Def_WassersteinDRO_Duality_wassersteinDistance

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

theorem solution : ¬ (∀ {p : ℕ} (x : ℕ → Fin p → ℝ) (β₀ : Fin p → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a A : ℝ) (hTail : QiFixedDesign.Concentration.LightTail μ a A) (hMean : ∫ u, u ∂μ = 0)
    (hDesign : QiFixedDesign.Concentration.GramLimit x)
    (κ : ℝ) (hκ : (∫ u, u ^ 2 ∂μ) ≤ κ)
    (η : ℝ) (hη : 0 < η) (hη₁ : η < 1),
    Tendsto (QiFixedDesign.Concentration.radiusTwo p κ η) atTop (𝓝 0) ∧
    ∀ N : ℕ, QiFixedDesign.Concentration.admissible x N →
      Measure.pi (fun _ : Fin N => μ)
        {ω | ENNReal.ofReal (QiFixedDesign.Concentration.radiusTwo p κ η N) ≤
          WassersteinDRO.Duality.wassersteinDistance 1
            (QiFixedDesign.Concentration.residualLaw x β₀ β₀ ω)
            (QiFixedDesign.Concentration.fittedResidualLaw x β₀ ω)} ≤ ENNReal.ofReal η) := by
  intro h
  let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1:ℝ) + Measure.dirac (-1:ℝ))
  have : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hint : ∀ f : ℝ → ℝ, ∫ u, f u ∂μ = (f 1 + f (-1)) / 2 := by
    intro f
    simp only [μ]
    rw [integral_smul_measure, integral_add_measure]
    · simp [integral_dirac]; ring
    · exact integrable_dirac enorm_lt_top
    · exact integrable_dirac enorm_lt_top
  have hl : ∀ f : ℝ → ℝ≥0∞, ∫⁻ u, f u ∂μ = (f 1 + f (-1)) / 2 := by
    intro f
    simp only [μ]
    rw [lintegral_smul_measure, lintegral_add_measure]
    simp [lintegral_dirac]
    rw [div_eq_mul_inv, mul_comm]
  have hmean : ∫ u, u ∂μ = 0 := by rw [hint (fun u => u)]; norm_num
  have hsq : ∫ u, u ^ 2 ∂μ = 1 := by rw [hint (fun u => u ^ 2)]; norm_num
  have hlt : QiFixedDesign.Concentration.LightTail μ 2 (Real.exp 1) := by
    refine ⟨by norm_num, by simpa using Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0), ?_⟩
    unfold QiFixedDesign.Concentration.exponentialMoment
    rw [hl]
    simp
    rw [← mul_two, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  let x : ℕ → Fin 0 → ℝ := fun _ => finZeroElim
  have hg : QiFixedDesign.Concentration.GramLimit x :=
    ⟨1, by simp, tendsto_const_nhds.congr (fun _ => Subsingleton.elim _ _)⟩
  have := h x finZeroElim μ 2 (Real.exp 1) hlt hmean hg 1 hsq.le (1/2) (by norm_num) (by norm_num)
  have h2 := this.2 1 ⟨by norm_num, by simp [QiFixedDesign.Concentration.gram]⟩
  have hr : QiFixedDesign.Concentration.radiusTwo 0 1 (1/2) 1 = 0 := by
    simp [QiFixedDesign.Concentration.radiusTwo]
  rw [hr] at h2
  simp at h2
