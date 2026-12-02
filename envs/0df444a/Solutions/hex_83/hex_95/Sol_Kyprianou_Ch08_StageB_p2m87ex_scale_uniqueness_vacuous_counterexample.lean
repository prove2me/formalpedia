-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness_vacuous_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T11:18:37.845344+00:00
-- url     : https://prove2.me/submissions/700c2bc5-dffd-43f1-9027-7deefb4c39bd

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (q : ℝ)
    (hv : ∀ θ : ℝ, 0 ≤ θ → q ≥ L.ψ θ) :
    (AvramDividend.Classical.IsScaleFunction L q (fun y => max y 0)) ∧
    (AvramDividend.Classical.IsScaleFunction L q (fun y => 2 * max y 0)) ∧
    ((fun y => max y 0) ≠ (fun y => 2 * max y 0)) := by
  have hscale : ∀ c : ℝ, 0 ≤ c →
      AvramDividend.Classical.IsScaleFunction L q (fun y => c * max y 0) := by
    intro c hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      show c * max y 0 = 0
      rw [max_eq_right (le_of_lt hy), mul_zero]
    · intro y hy
      show 0 ≤ c * max y 0
      rw [max_eq_left hy]
      exact mul_nonneg hc hy
    · exact (continuous_const.mul (Continuous.max continuous_id continuous_const)).continuousOn
    · intro a ha b hb hab
      show c * max a 0 ≤ c * max b 0
      rw [max_eq_left (Set.mem_Ici.mp ha), max_eq_left (Set.mem_Ici.mp hb)]
      exact mul_le_mul_of_nonneg_left hab hc
    · intro θ hθ hq
      exfalso
      exact (lt_irrefl q) (lt_of_lt_of_le hq (hv θ hθ))
  have h1 := hscale 1 (by simp)
  have h2 := hscale 2 (by simp)
  have h1' : AvramDividend.Classical.IsScaleFunction L q (fun y => max y 0) := by
    simpa only [one_mul] using h1
  refine ⟨h1', h2, ?_⟩
  intro heq
  have h := congrFun heq (1 : ℕ)
  rw [max_eq_left (by simp : (0 : ℕ) ≤ 1)] at h
  rw [mul_one] at h
  exact absurd h (by simp)
