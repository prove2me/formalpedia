-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.avram_psi_quadratic_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:25:39.510488+00:00
-- url     : https://prove2.me/submissions/24a22e39-41b8-4387-ac29-41b964c56b71

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg
import Theorems.hex_1f.hex_93.Thm_AvramDividend_Classical_exp_neg_remainder_bounds

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ≥ 1, X.ψ θ ≤ C*θ^2 := by
  let B : ℝ → ℝ := fun y => min 1 (y^2)
  have hBi : Integrable B X.ν := by
    exact (lintegral_ofReal_ne_top_iff_integrable
      ((measurable_const.min (measurable_id.pow_const (2 : ℕ)) (α := ℝ)).aestronglyMeasurable)
      (Eventually.of_forall fun y => le_min zero_le_one (sq_nonneg y))).1 X.ν_integrable.ne
  let M := ∫ y in Iio (0 : ℝ), B y ∂X.ν
  have hM : 0 ≤ M := integral_nonneg (fun _ => le_min zero_le_one (sq_nonneg _))
  refine ⟨|X.c| + X.σ^2 / 2 + M + 1, by positivity, ?_⟩
  intro θ hθ
  have hθ0 : 0 ≤ θ := by linarith
  let J := fun y : ℝ => Real.exp (θ*y) - 1 - θ*y*(Ioo (-1 : ℝ) 1).indicator 1 y
  have hJ : IntegrableOn J (Iio (0 : ℝ)) X.ν :=
    levy_compensated_jump_integrable_nonneg X θ hθ0
  have hcmp (y : ℝ) (hy : y ∈ Iio (0 : ℝ)) : J y ≤ θ^2 * B y := by
    change y < 0 at hy
    have hz := mul_nonpos_of_nonneg_of_nonpos hθ0 hy.le
    by_cases h : -1 < y
    · have hset : y ∈ Ioo (-1 : ℝ) 1 := ⟨h,by linarith⟩
      have hh : y^2 ≤ 1 := by nlinarith
      simp only [J,Set.indicator_of_mem hset,Pi.one_apply,mul_one,B,min_eq_right hh]
      exact (exp_neg_remainder_bounds (θ*y) hz).2.trans_eq (by ring)
    · have hset : y ∉ Ioo (-1 : ℝ) 1 := fun ht => h ht.1
      have hB : 0 ≤ B y := le_min zero_le_one (sq_nonneg y)
      have hex := Real.exp_le_one_iff.mpr hz
      simp only [J,Set.indicator_of_notMem hset,mul_zero,sub_zero]
      exact (sub_nonpos.mpr hex).trans (mul_nonneg (sq_nonneg _) hB)
  have hInt := setIntegral_mono_on hJ ((hBi.integrableOn (s := Iio 0)).const_mul (θ^2))
    measurableSet_Iio hcmp
  rw [integral_const_mul] at hInt
  change X.c*θ + X.σ^2*θ^2/2 + (∫ y in Iio (0 : ℝ), J y ∂X.ν) ≤
    (|X.c| + X.σ^2 / 2 + M + 1)*θ^2
  have hlin : X.c * θ ≤ |X.c| * θ^2 := by
    calc
      _ ≤ |X.c| *θ := mul_le_mul_of_nonneg_right (le_abs_self _) hθ0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  change (∫ y in Iio (0 : ℝ), J y ∂X.ν) ≤ θ^2*M at hInt
  nlinarith [sq_nonneg θ]
