-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_generator_uniform_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T08:29:20.18986+00:00
-- url     : https://prove2.me/submissions/f82d667e-4306-4846-96bb-ba056e675b97

import Mathlib
import Theorems.hex_48.hex_5f.Thm_AvramDividend_Classical_avram_wave4_p3_generator_integrand_uniform_near_C2_quadratic_bound
import Theorems.hex_8b.hex_79.Thm_AvramDividend_Classical_avram_locmoll_band_generator_far_envelope
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc l u, ∀ y < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ K * min 1 (y ^ 2) := by 
  obtain ⟨r,A,hr,hrle,hA,hnear⟩ :=
    avram_wave4_p3_generator_integrand_uniform_near_C2_quadratic_bound
      X g (u+1) l u hl hlu (by linarith) hg.contDiffOn
  obtain ⟨B,hB,hfar⟩ := avram_locmoll_band_generator_far_envelope X g hg hZero l u hl hlu r hr
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro x hx y hy
  by_cases hyFar : y ≤ -r
  · exact (hfar x hx y hy hyFar).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hyNear : y ∈ Ioo (-r) 0 := ⟨lt_of_not_ge hyFar,hy⟩
    have hr1 : r ≤ 1 := hrle.trans (min_le_right _ _)
    have hyLower : (-1 : ℝ) < y := by linarith [hyNear.1]
    have hySquare : y^2 ≤ 1 := by
      have hpos : 0 ≤ (1+y)*(1-y) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [min_eq_right hySquare]
    exact (hnear x hx y hyNear).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y))
