-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_measure_halfopen_grid_prefix_sum
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:16:02.111136+00:00
-- url     : https://prove2.me/submissions/ee6004fe-4385-47b5-bd8b-7aeab0647c5c

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Interval.Set.Disjoint
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem solution
    {E : Type*} [MeasurableSpace E] (μ : Measure (ℝ × E))
    (a : ℕ → ℝ≥0) (ha : Monotone a) (B : Set E) (hB : MeasurableSet B)
    (k : ℕ) :
    μ (Ioc (a 0 : ℝ) (a k : ℝ) ×ˢ B) =
      ∑ i ∈ Finset.range k, μ (Ioc (a i : ℝ) (a (i+1) : ℝ) ×ˢ B) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h0k : (a 0 : ℝ) ≤ (a k : ℝ) := NNReal.coe_le_coe.mpr (ha (Nat.zero_le k))
    have hkk : (a k : ℝ) ≤ (a (k + 1) : ℝ) := NNReal.coe_le_coe.mpr (ha (Nat.le_succ k))
    have hunion : Ioc (a 0 : ℝ) (a (k + 1) : ℝ) ×ˢ B =
        (Ioc (a 0 : ℝ) (a k : ℝ) ×ˢ B) ∪ (Ioc (a k : ℝ) (a (k + 1) : ℝ) ×ˢ B) := by
      rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc h0k hkk]
    have hdisj : Disjoint (Ioc (a 0 : ℝ) (a k : ℝ) ×ˢ B)
        (Ioc (a k : ℝ) (a (k + 1) : ℝ) ×ˢ B) :=
      Set.disjoint_left.mpr fun _ hz1 hz2 => not_lt_of_ge hz1.1.2 hz2.1.1
    have hmeas : MeasurableSet (Ioc (a k : ℝ) (a (k + 1) : ℝ) ×ˢ B) :=
      measurableSet_Ioc.prod hB
    rw [hunion, measure_union hdisj hmeas, Finset.sum_range_succ, ih]
