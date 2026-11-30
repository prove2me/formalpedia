-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec10_poisson_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:36:13.098486+00:00
-- url     : https://prove2.me/submissions/570da56e-74fd-437b-ba45-67a23b9e983e

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

theorem solution (n : ℝ) (hn : 0 ≤ n) (M : ℕ) :
    1 - Real.exp ((M : ℝ) - n/2) ≤
      (poissonMeasure (Real.toNNReal n) {k | M ≤ k}).toReal := by
  set r := Real.toNNReal n with hr
  have hrn : (r : ℝ) = n := Real.coe_toNNReal n hn
  have hset : {k : ℕ | k < M} = ((Finset.range M : Finset ℕ) : Set ℕ) := by
    ext k; simp
  have hlow : (poissonMeasure r).real {k | k < M} = ∑ k ∈ Finset.range M,
      Real.exp (-(r:ℝ)) * (r:ℝ)^k / k ! := by
    rw [hset, ← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [poissonMeasure_real_singleton]
  have hbound : ∑ k ∈ Finset.range M, Real.exp (-(r:ℝ)) * (r:ℝ)^k / k ! ≤
      Real.exp (-(r:ℝ)) * 2^M * Real.exp ((r:ℝ)/2) := by
    have h1 : ∑ k ∈ Finset.range M, Real.exp (-(r:ℝ)) * (r:ℝ)^k / k ! ≤
        ∑ k ∈ Finset.range M, Real.exp (-(r:ℝ)) * 2^M * (((r:ℝ)/2)^k / k !) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkM : k ≤ M := (Finset.mem_range.1 hk).le
      have hr0 : (0:ℝ) ≤ r := r.2
      have : (r:ℝ)^k = 2^k * ((r:ℝ)/2)^k := by rw [← mul_pow]; ring
      rw [this]
      have h2 : (2:ℝ)^k ≤ 2^M := pow_le_pow_right₀ (by norm_num) hkM
      have h3 : 0 ≤ ((r:ℝ)/2)^k / k ! := by positivity
      have h4 : 0 ≤ Real.exp (-(r:ℝ)) := (Real.exp_pos _).le
      calc Real.exp (-(r:ℝ)) * (2^k * ((r:ℝ)/2)^k) / k !
          = Real.exp (-(r:ℝ)) * 2^k * (((r:ℝ)/2)^k / k !) := by ring
        _ ≤ Real.exp (-(r:ℝ)) * 2^M * (((r:ℝ)/2)^k / k !) := by gcongr
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    gcongr
    exact Real.sum_le_exp_of_nonneg (by positivity) M
  have h2e : (2:ℝ)^M ≤ Real.exp M := by
    rw [← Real.exp_one_pow]
    gcongr
    have := Real.add_one_le_exp (1:ℝ); linarith
  have hfin : (poissonMeasure r).real {k | k < M} ≤ Real.exp ((M:ℝ) - n/2) := by
    rw [hlow]
    refine hbound.trans ?_
    rw [hrn]
    calc Real.exp (-n) * 2^M * Real.exp (n/2) ≤ Real.exp (-n) * Real.exp M * Real.exp (n/2) := by
          gcongr
      _ = Real.exp ((M:ℝ) - n/2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hcompl : {k : ℕ | M ≤ k} = {k | k < M}ᶜ := by ext k; simp
  rw [hcompl, ← measureReal_def, probReal_compl_eq_one_sub (by measurability)]
  linarith
