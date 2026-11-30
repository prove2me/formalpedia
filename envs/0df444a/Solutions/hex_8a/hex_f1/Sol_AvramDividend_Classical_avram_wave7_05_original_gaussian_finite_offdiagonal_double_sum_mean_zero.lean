-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_05_original_gaussian_finite_offdiagonal_double_sum_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T14:57:08.202895+00:00
-- url     : https://prove2.me/submissions/45b7c049-4649-4333-99ed-b28d9e325979

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_93.hex_c3.Thm_AvramDividend_Classical_avram_wave7_05_original_gaussian_finite_disjoint_predictable_L2_pairwise_cross_zero

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hν : X.ν = 0)
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (s t : ι → ℝ≥0) (G : ι → Ω → ℝ)
    (hst : ∀ i ∈ S, s i ≤ t i)
    (hSep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ s j ∨ t j ≤ s i)
    (hGown : ∀ i ∈ S, Measurable[𝓕.rightCont (s i)] (G i))
    (hGpair : ∀ i ∈ S, ∀ j ∈ S, t i ≤ s j →
      Measurable[𝓕.rightCont (s j)] (G i))
    (hLp : ∀ i ∈ S, MemLp (fun ω =>
      G i ω * (X.X (t i) ω - X.X (s i) ω -
        ((t i - s i) : ℝ) * X.c)) 2 P) :
    let F : ι → Ω → ℝ := fun i ω =>
      G i ω * (X.X (t i) ω - X.X (s i) ω -
        ((t i - s i) : ℝ) * X.c)
    Integrable (fun ω =>
      ∑ i ∈ S, ∑ j ∈ S.erase i, F i ω * F j ω) P ∧
    (∫ ω, ∑ i ∈ S, ∑ j ∈ S.erase i, F i ω * F j ω ∂P) = 0 := by
  classical
  let F : ι → Ω → ℝ := fun i ω =>
    G i ω * (X.X (t i) ω - X.X (s i) ω -
      ((t i - s i) : ℝ) * X.c)
  change Integrable (fun ω =>
      ∑ i ∈ S, ∑ j ∈ S.erase i, F i ω * F j ω) P ∧
    (∫ ω, ∑ i ∈ S, ∑ j ∈ S.erase i, F i ω * F j ω ∂P) = 0
  have hPair :=
    avram_wave7_05_original_gaussian_finite_disjoint_predictable_L2_pairwise_cross_zero
      X hν S s t G hst hSep hGown hGpair hLp
  dsimp only at hPair
  have hRow : ∀ i ∈ S,
      Integrable (fun ω => ∑ j ∈ S.erase i, F i ω * F j ω) P ∧
      (∫ ω, ∑ j ∈ S.erase i, F i ω * F j ω ∂P) = 0 := by
    intro i hi
    have hOne : ∀ j ∈ S.erase i,
        Integrable (fun ω => F i ω * F j ω) P ∧
        (∫ ω, F i ω * F j ω ∂P) = 0 := by
      intro j hj
      obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
      have h := hPair i hi j hjS (Ne.symm hji)
      have hfi : (F i * F j) = (fun ω => F i ω * F j ω) := by
        funext ω
        simp only [Pi.mul_apply]
      have hInt : Integrable (fun ω => F i ω * F j ω) P := by
        rw [←hfi]
        exact h.1
      refine ⟨hInt, ?_⟩
      exact h.2
    have hInt : ∀ j ∈ S.erase i,
        Integrable (fun ω => F i ω * F j ω) P := by
      intro j hj
      exact (hOne j hj).1
    constructor
    · exact integrable_finset_sum (S.erase i) hInt
    · rw [integral_finset_sum (S.erase i) hInt]
      exact Finset.sum_eq_zero (by
        intro j hj
        exact (hOne j hj).2)
  have hAll : ∀ i ∈ S,
      Integrable (fun ω => ∑ j ∈ S.erase i, F i ω * F j ω) P := by
    intro i hi
    exact (hRow i hi).1
  constructor
  · exact integrable_finset_sum S hAll
  · rw [integral_finset_sum S hAll]
    exact Finset.sum_eq_zero (by
      intro i hi
      exact (hRow i hi).2)
