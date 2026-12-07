-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.no_neg_atoms_ae
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:41:35.167846+00:00
-- url     : https://prove2.me/submissions/f785ffad-4acf-490c-be55-f29b86b106aa

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Set.Iio 0) = 0)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N.N ω (Set.Ioc 0 (t : ℝ) ×ˢ Set.Iio 0) = 0 := by
  -- The count on a zero-intensity set is Poisson(0), hence zero a.s.
  -- First: the reference intensity of (0, q] x (-inf, 0) is 0.
  have hint : ∀ q : ℚ,
      LevyStochCalc.Poisson.referenceIntensity ν
        (Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio 0) = 0 := by
    intro q
    unfold LevyStochCalc.Poisson.referenceIntensity
    rw [Measure.prod_prod, hneg, mul_zero]
  -- The Poisson(0) law on ENNReal puts all mass at 0.
  have h0c : LevyStochCalc.Poisson.poissonMeasureENN 0 {0}ᶜ = 0 := by
    have hpre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' {0}ᶜ = {0}ᶜ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
        ne_eq, Nat.cast_eq_zero, Set.mem_compl_iff, Set.mem_singleton_iff]
    have hmeas_cast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := by measurability
    rw [LevyStochCalc.Poisson.poissonMeasureENN,
      Measure.map_apply hmeas_cast (measurableSet_singleton 0).compl, hpre,
      measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
      measure_univ, ProbabilityTheory.poissonMeasure_singleton]
    simp
  -- For each rational q, the count on (0, q] x (-inf, 0) is a.s. 0.
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, N.N ω (Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio 0) = 0 := by
    intro q
    by_cases hq0 : (0 : ℝ) ≤ q
    · have hmeas : MeasurableSet (Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
        measurableSet_Ioc.prod measurableSet_Iio
      have hlaw := N.poisson_law hmeas (by rw [hint q]; exact ENNReal.zero_ne_top)
      rw [hint q] at hlaw
      rw [MeasureTheory.ae_iff]
      have hset : {ω | ¬ N.N ω (Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio (0 : ℝ)) = 0}
          = (fun ω => N.N ω (Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio (0 : ℝ))) ⁻¹' {0}ᶜ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_singleton_iff, ne_eq]
      rw [hset, ← Measure.map_apply (N.measurable_eval hmeas)
        (measurableSet_singleton 0).compl, hlaw]
      exact h0c
    · have hempty : Set.Ioc (0 : ℝ) (q : ℝ) = ∅ :=
        Set.Ioc_eq_empty (not_lt_of_ge (le_of_lt (lt_of_not_ge hq0)))
      apply Filter.Eventually.of_forall
      intro ω
      rw [hempty, Set.empty_prod]
      exact measure_empty
  -- Countable union over rational times: one null set for all rationals.
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ,
      N.N ω (Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio (0 : ℝ)) = 0 :=
    MeasureTheory.ae_all_iff.mpr hq
  -- Monotonicity in t extends from rationals to all reals.
  filter_upwards [hall] with ω hω t
  obtain ⟨q, hqgt⟩ := exists_rat_gt (t : ℝ)
  have hsub : Set.Ioc 0 (t : ℝ) ×ˢ Set.Iio (0 : ℝ)
      ⊆ Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio (0 : ℝ) :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right (le_of_lt hqgt)) (Set.Subset.refl _)
  have hle : N.N ω (Set.Ioc 0 (t : ℝ) ×ˢ Set.Iio (0 : ℝ)) ≤ 0 := by
    have h : N.N ω (Set.Ioc 0 (t : ℝ) ×ˢ Set.Iio (0 : ℝ))
        ≤ N.N ω (Set.Ioc 0 (q : ℝ) ×ˢ Set.Iio (0 : ℝ)) := measure_mono hsub
    rw [hω q] at h
    exact h
  exact le_antisymm hle bot_le
