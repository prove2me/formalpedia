-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_filtered_avram_exact_triplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:45:16.982192+00:00
-- url     : https://prove2.me/submissions/3a773620-b083-49bf-845a-218778ca7d1e

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e5.hex_27.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_triplet_eq

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The filtered representative can be taken with exactly the source
coefficients, with no completeness or finite-mean assumption. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    ∃ (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F),
      (∀ᵐ ω ∂P, ∀ t, A.X t ω = D.X t ω) ∧
      A.c = D.triplet.drift ∧ A.σ = D.gaussianCoefficient ∧ A.ν = D.triplet.levyMeasure ∧
      ∀ β : ℝ, 0 ≤ β → A.ψ β = ψ β := by
  obtain ⟨F, A, hA, hAψ⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hexp (θ : ℝ) (hθ : 0 ≤ θ) :
      AvramDividend.Classical.laplaceExponent
        D.triplet.drift D.gaussianCoefficient D.triplet.levyMeasure θ = ψ θ := by
    rcases hθ.eq_or_lt with he | hp
    · subst θ
      have hz := (hψ 0 1 le_rfl zero_lt_one).2
      simpa [AvramDividend.Classical.laplaceExponent, SpectrallyNegativeModel.toData, measureReal_def] using hz.symm
    · have h := source_result8_6_zero_discount_v3_unbounded_triplet_eq P D ψ hψ θ hp
      have hk :
          (∫ y in Iio (0 : ℝ),
            (Real.exp (θ * y) - 1 - (if -1 < y then θ * y else 0)) / θ
              ∂D.triplet.levyMeasure) =
          (∫ y in Iio (0 : ℝ),
            (Real.exp (θ * y) - 1 - θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y)
              ∂D.triplet.levyMeasure) / θ := by
        rw [← integral_div]
        apply setIntegral_congr_fun measurableSet_Iio
        intro y hy
        have hy' : y < 1 := hy.trans zero_lt_one
        by_cases hy1 : -1 < y
        · have hm : y ∈ Ioo (-1 : ℝ) 1 := ⟨hy1, hy'⟩
          simp [hy1, hm]
        · have hm : y ∉ Ioo (-1 : ℝ) 1 := fun hm => hy1 hm.1
          simp [hy1, hm]
      rw [hk] at h
      unfold AvramDividend.Classical.laplaceExponent
      field_simp [hp.ne'] at h ⊢
      nlinarith [h]
  let B : AvramDividend.Classical.SpectrallyNegativeLevy P F :=
    { A with
      c := D.triplet.drift
      σ := D.gaussianCoefficient
      ν := D.triplet.levyMeasure
      σ_nonneg := D.gaussianNonnegative
      ν_Ici := D.negativeJumps
      ν_integrable := D.triplet.levyMeasure_isLevyMeasure.2
      laplace := by
        intro t β hβ
        rw [hexp β hβ, ← hAψ β hβ]
        exact A.laplace t β hβ }
  refine ⟨F, B, hA, rfl, rfl, rfl, ?_⟩
  exact hexp
