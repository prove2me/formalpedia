-- Prove2me | solution 1 for BosonicResources.lemma_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T07:35:27.771205+00:00
-- url     : https://prove2.me/submissions/64af2580-947e-4bc5-b220-415c63233ccf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Theorems.hex_4a.hex_7d.Thm_BosonicResources_lemma_B1
import Theorems.hex_cf.hex_76.Thm_BosonicResources_lemma_B2
import Theorems.hex_13.hex_79.Thm_BosonicResources_lemma_B3
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn
open MarkovChainCLT (tvDist)

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

/-- The total variation distance is non-negative. -/
private lemma tvDist_nonneg' {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : 0 ≤ tvDist μ ν := by
  unfold MarkovChainCLT.tvDist
  apply Real.sSup_nonneg
  rintro r ⟨A, _, rfl⟩
  exact abs_nonneg _

/-- The constant of Lemma B.2 is at most `c₂ √n` for `n ≥ 1`. -/
private lemma const_B2 (n : ℕ) (hn : 1 ≤ n) :
    200 * (1 / Real.sqrt 2 + (1 + Real.sqrt 3) / 4 * Real.sqrt (2 * n)) ≤
      200 * (1 / Real.sqrt 2 + (1 + Real.sqrt 3) / 4 * Real.sqrt 2) * Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have h2 : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h1 : 1 / Real.sqrt 2 ≤ 1 / Real.sqrt 2 * Real.sqrt n :=
    le_mul_of_one_le_right (by positivity) hn1
  rw [h2]
  nlinarith

theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ c₃ : ℝ, 0 < c₃ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ (ρ₁ ρ₂ : State (Occupation (Fin n))) (μ₁ μ₂ : Fin n ⊕ Fin n → ℝ)
          (S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        IsGaussianState ρ₁ μ₁ S₁ → IsGaussianState ρ₂ μ₂ S₂ →
        traceDist ρ₁.coefficients ρ₂.coefficients ≤ ENNReal.ofReal c₀ →
        (ENNReal.ofReal (c₁ * tvDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
              (multivariateGaussian (WithLp.toLp 2 μ₂) S₂)) ≤
            traceDist ρ₁.coefficients ρ₂.coefficients ∧
          traceDist ρ₁.coefficients ρ₂.coefficients ≤
            ENNReal.ofReal (c₂ * Real.sqrt n * tvDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
              (multivariateGaussian (WithLp.toLp 2 μ₂) S₂))) ∧
        (IsPure ρ₁ → IsPure ρ₂ →
          traceDist ρ₁.coefficients ρ₂.coefficients ≤
            ENNReal.ofReal (c₃ * tvDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
              (multivariateGaussian (WithLp.toLp 2 μ₂) S₂))) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  refine ⟨Real.sqrt 2 / 480000, by positivity, Real.sqrt 2 / 400, by positivity,
    200 * (1 / Real.sqrt 2 + (1 + Real.sqrt 3) / 4 * Real.sqrt 2), by positivity, 150, by norm_num, ?_⟩
  intro n hn ρ₁ ρ₂ μ₁ μ₂ S₁ S₂ h₁ h₂ hsmall
  set TV : ℝ := tvDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
    (multivariateGaussian (WithLp.toLp 2 μ₂) S₂) with hTV
  have hTV0 : 0 ≤ TV := tvDist_nonneg' _ _
  -- Lemma B.1 applies, since `√2/480000 ≤ √2/240000`
  have hsmall' : traceDist ρ₁.coefficients ρ₂.coefficients ≤
      ENNReal.ofReal (Real.sqrt 2 / 240000) :=
    hsmall.trans (ENNReal.ofReal_le_ofReal (by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith))
  have hB1 := lemma_B1 ρ₁ ρ₂ μ₁ μ₂ S₁ S₂ h₁ h₂ hsmall'
  rw [← hTV] at hB1
  -- hence the Wigner distributions are within total variation distance `1/1200`
  have hTVsmall : TV < 1 / 600 := by
    have h := hB1.trans hsmall
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    have h' : TV ≤ 1 / 1200 := by
      by_contra hcon
      rw [not_le] at hcon
      have : Real.sqrt 2 / 480000 < Real.sqrt 2 / 400 * TV := by
        have e : Real.sqrt 2 / 480000 = Real.sqrt 2 / 400 * (1 / 1200) := by ring
        rw [e]
        exact mul_lt_mul_of_pos_left hcon (by positivity)
      linarith
    linarith
  refine ⟨⟨hB1, ?_⟩, fun hp₁ hp₂ => ?_⟩
  · have hB2 := lemma_B2 ρ₁ ρ₂ μ₁ μ₂ S₁ S₂ h₁ h₂ hTVsmall
    rw [← hTV] at hB2
    exact hB2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (const_B2 n hn) hTV0))
  · have hB3 := lemma_B3 ρ₁ ρ₂ μ₁ μ₂ S₁ S₂ h₁ h₂ hp₁ hp₂ hTVsmall
    rw [← hTV] at hB3
    exact hB3
