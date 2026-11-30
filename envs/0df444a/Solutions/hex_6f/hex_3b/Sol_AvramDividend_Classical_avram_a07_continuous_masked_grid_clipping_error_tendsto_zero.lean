-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_continuous_masked_grid_clipping_error_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:52:25.35128+00:00
-- url     : https://prove2.me/submissions/95f40825-8336-4be0-b479-26d350db9295

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.NNReal.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Set
open scoped NNReal Topology BigOperators

/-- A bounded masked full-grid sum differs from its stopped-grid
version by a vanishing final-cell contribution on a continuous path. -/
theorem solution (R : ℝ≥0 → ℝ) (ρ : ℝ≥0)
    (hR : ContinuousAt R ρ)
    (s : ℕ → ℕ → ℝ≥0) (δ : ℕ → ℝ≥0)
    (hs : ∀ m, Monotone (s m))
    (hwidth : ∀ m i, s m (i+1) - s m i ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0))
    (G : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ m i, |G m i| ≤ B)
    (hMask : ∀ m i, ρ ≤ s m i → G m i = 0) :
    Tendsto (fun m => (∑ i ∈ Finset.range (m+1),
      G m i * (R (s m (i+1)) - R (s m i))) -
      (∑ i ∈ Finset.range (m+1),
      G m i * (R (min (s m (i+1)) ρ) - R (min (s m i) ρ))))
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB1 : 0 < B+1 := by linarith
  have hη : 0 < ε/(B+1) := div_pos hε hB1
  obtain ⟨r, hr, hRr⟩ := Metric.continuousAt_iff.mp hR (ε/(B+1)) hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ r hr
  refine ⟨N, fun m hm => ?_⟩
  let H : ℕ → ℝ := fun i => if s m i < ρ then 0 else 1
  let A : ℕ → ℝ := fun i => G m i *
    ((R (s m (i+1)) - R (s m i)) -
      (R (min (s m (i+1)) ρ) - R (min (s m i) ρ)))
  have hHmono (i : ℕ) : 0 ≤ H (i+1) - H i := by
    have hh := hs m (Nat.le_succ i)
    by_cases hnext : s m (i+1) < ρ
    · have hp := hh.trans_lt hnext
      simp [H, hnext, hp]
    · by_cases hp : s m i < ρ <;> simp [H, hnext, hp]
  have hcell (i : ℕ) : |A i| ≤ B*(ε/(B+1))*(H (i+1)-H i) := by
    have hnon : 0 ≤ B*(ε/(B+1)) := mul_nonneg hB hη.le
    by_cases hprev : s m i < ρ
    · by_cases hnext : s m (i+1) < ρ
      · simp [A, H, hprev, hnext, min_eq_left hprev.le, min_eq_left hnext.le]
      · have hρ : ρ ≤ s m (i+1) := le_of_not_gt hnext
        have hd : dist (s m (i+1)) ρ < r := by
          have hwidth' : (s m (i+1) : ℝ) - (s m i : ℝ) ≤ (δ m : ℝ) := by
            rw [← NNReal.coe_sub (hs m (Nat.le_succ i))]
            exact NNReal.coe_le_coe.mpr (hwidth m i)
          have hδr := hN m hm
          rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero,
            abs_of_nonneg (NNReal.coe_nonneg _)] at hδr
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
            (NNReal.coe_le_coe.mpr hρ))]
          have hp : (s m i : ℝ) ≤ (ρ : ℝ) := NNReal.coe_le_coe.mpr hprev.le
          linarith
        have hRd := hRr hd
        rw [Real.dist_eq] at hRd
        have hA : A i = G m i * (R (s m (i+1)) - R ρ) := by
          dsimp [A]
          rw [min_eq_right hρ, min_eq_left hprev.le]
          ring
        rw [hA, abs_mul]
        simp only [H, if_pos hprev, if_neg hnext, sub_zero, mul_one]
        exact mul_le_mul (hG m i) hRd.le (abs_nonneg _) hB
    · have hz := hMask m i (le_of_not_gt hprev)
      rw [show A i = 0 by simp [A, hz], abs_zero]
      exact mul_nonneg hnon (hHmono i)
  have htel : ∀ k : ℕ, (∑ i ∈ Finset.range k, (H (i+1)-H i)) = H k-H 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hHend : H (m+1)-H 0 ≤ 1 := by
    dsimp [H]
    split_ifs <;> linarith
  have hEq : (∑ i ∈ Finset.range (m+1),
      G m i * (R (s m (i+1))-R (s m i))) -
      (∑ i ∈ Finset.range (m+1),
      G m i * (R (min (s m (i+1)) ρ)-R (min (s m i) ρ))) =
      ∑ i ∈ Finset.range (m+1), A i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [A]
    ring
  rw [Real.dist_eq, sub_zero, hEq]
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), |A i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m+1), B*(ε/(B+1))*(H (i+1)-H i) :=
      Finset.sum_le_sum (fun i _ => hcell i)
    _ = B*(ε/(B+1))*(H (m+1)-H 0) := by rw [← Finset.mul_sum, htel]
    _ ≤ B*(ε/(B+1))*1 :=
      mul_le_mul_of_nonneg_left hHend (mul_nonneg hB hη.le)
    _ < ε := by
      rw [mul_one, ← mul_div_assoc, div_lt_iff₀ hB1]
      nlinarith
