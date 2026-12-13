-- Prove2me | solution 1 for RefractedLevy2010.Bridges.orderedRamp
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:59:37.476168+00:00
-- url     : https://prove2.me/submissions/ace1a819-3739-41d9-ae20-46f278e62c74

import Mathlib

open Filter
open scoped Topology NNReal

theorem solution (b : ℝ) :
    ∃ r : ℕ → ℝ → ℝ,
      (∀ n, Continuous (r n)) ∧ (∀ n, Monotone (r n)) ∧ (∀ z, Monotone (fun n => r n z)) ∧
      (∀ n z, 0 ≤ r n z ∧ r n z ≤ 1) ∧
      (∀ n x y, |r n x - r n y| ≤ ((n : ℝ)+1) * |x-y|) ∧
      ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)) := by
  let r : ℕ → ℝ → ℝ := fun n z => min 1 (((n : ℝ)+1) * max 0 (z-b))
  have hL (n : ℕ) : LipschitzWith ((n : ℝ≥0)+1) (r n) := by
    have hsub : LipschitzWith 1 (fun z : ℝ => z - b) :=
      LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
    have hm : LipschitzWith 1 (fun z : ℝ => max 0 (z-b)) := hsub.const_max 0
    have hmul : LipschitzWith ((n : ℝ≥0)+1) (fun z : ℝ => ((n : ℝ)+1) * max 0 (z-b)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul]
        using (hm.dist_le_mul x y)) (by positivity)
    exact hmul.const_min 1
  refine ⟨r, fun n => (hL n).continuous, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x y hxy
    exact min_le_min_left _ (mul_le_mul_of_nonneg_left
      (max_le_max_left _ (sub_le_sub_right hxy _)) (by positivity))
  · intro z n m hnm
    apply min_le_min_left
    apply mul_le_mul_of_nonneg_right _ (le_max_left 0 (z-b))
    have h : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith
  · intro n z
    exact ⟨le_min zero_le_one (mul_nonneg (by positivity) (le_max_left _ _)), min_le_left _ _⟩
  · intro n x y
    simpa only [Real.dist_eq, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      using (hL n).dist_le_mul x y
  · intro z
    by_cases hz : b < z
    · rw [if_pos hz]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ?_)
      obtain ⟨N,hN⟩ := exists_nat_ge (1 / (z-b))
      refine ⟨N, fun n hn => ?_⟩
      have hp : 0 < z-b := sub_pos.mpr hz
      have hbig : 1 ≤ ((n : ℝ)+1) * (z-b) :=
        (div_le_iff₀ hp).mp (hN.trans (by exact_mod_cast Nat.le_succ_of_le hn))
      simp [r, max_eq_right hp.le, min_eq_left hbig]
    · rw [if_neg hz]
      have heq : (fun n => r n z) = fun _ => 0 := by
        funext n
        simp [r, max_eq_left (sub_nonpos.mpr (le_of_not_gt hz))]
      rw [heq]
      exact tendsto_const_nhds
