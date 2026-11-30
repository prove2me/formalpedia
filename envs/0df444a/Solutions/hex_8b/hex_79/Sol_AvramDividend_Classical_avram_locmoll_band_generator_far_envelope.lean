-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_generator_far_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T08:29:16.904175+00:00
-- url     : https://prove2.me/submissions/3ef9f947-18c8-41a6-84db-c93e7b37f48d

import Mathlib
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
    (l u : ℝ) (hl : 0 < l) (hlu : l < u)
    (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc l u, ∀ y < 0, y ≤ -r →
      ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ K * min 1 (y ^ 2) := by 
  have hd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  obtain ⟨A,hA⟩ := (isCompact_Icc.image hg.continuous.norm : IsCompact ((fun z : ℝ => ‖g z‖) '' Icc 0 u)).bddAbove
  obtain ⟨B,hB⟩ := (isCompact_Icc.image hd.norm : IsCompact ((fun z : ℝ => ‖deriv g z‖) '' Icc l u)).bddAbove
  let K := 2 * max A 0 + max B 0
  let m := min 1 (r^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : 0 < m := lt_min one_pos (sq_pos_of_pos hr)
  have hbound : ∀ t ≤ u, |g t| ≤ max A 0 := by
    intro t ht
    by_cases hz : t ≤ 0
    · rw [hZero t hz,abs_zero]
      exact le_max_right _ _
    · exact (hA ⟨t,⟨le_of_not_ge hz,ht⟩,rfl⟩).trans (le_max_left _ _)
  refine ⟨K/m,div_nonneg hK hm.le,?_⟩
  intro x hx y hy hyr
  have hder : |deriv g x| ≤ max B 0 := (hB ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  have hdiff : |g (x+y) - g x| ≤ 2 * max A 0 := by
    have h := abs_sub (g (x+y)) (g x)
    have h1 := hbound (x+y) (by linarith [hx.2])
    have h2 := hbound x hx.2
    linarith
  have hcomp : |deriv g x * y * (Ioo (-1 : ℝ) 1).indicator 1 y| ≤ max B 0 := by
    by_cases hyI : y ∈ Ioo (-1 : ℝ) 1
    · rw [show (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y = 1 by simp [hyI],mul_one,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_lt.2 hyI).le).trans hder
    · rw [show (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y = 0 by simp [hyI],mul_zero,abs_zero]
      exact le_max_right _ _
  have hgB : ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ K := by
    rw [Real.norm_eq_abs]
    unfold SpectrallyNegativeLevy.generatorIntegrand
    exact (abs_sub _ _).trans (add_le_add hdiff hcomp)
  have hmin : m ≤ min 1 (y^2) := min_le_min le_rfl (by nlinarith [sq_nonneg (r+y)])
  calc
    _ ≤ K := hgB
    _ = K/m*m := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (div_nonneg hK hm.le)
