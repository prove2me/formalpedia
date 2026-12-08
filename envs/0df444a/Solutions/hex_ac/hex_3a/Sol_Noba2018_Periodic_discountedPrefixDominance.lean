-- Prove2me | solution 1 for Noba2018.Periodic.discountedPrefixDominance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:40:10.965231+00:00
-- url     : https://prove2.me/submissions/cedb9aeb-2013-4ae7-b00f-cead76a273a7

import Mathlib

open scoped BigOperators ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (a b w : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 ≤ w i) (hwdec : Antitone w)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range n, b i) :
    (∑' i : ℕ, ENNReal.ofReal (w i*a i)) ≤
      ∑' i : ℕ, ENNReal.ofReal (w i*b i) := by
  have hc (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, (b i-a i) := by
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (h n)
  have he (n : ℕ) : w n*(∑ i ∈ Finset.range (n+1), (b i-a i)) ≤
      ∑ i ∈ Finset.range (n+1), (w i*(b i-a i)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := mul_le_mul_of_nonneg_right (hwdec (Nat.le_succ n)) (hc (n+1))
      have ht := hd.trans ih
      rw [Finset.sum_range_succ (fun i => b i-a i) (n+1),
        Finset.sum_range_succ (fun i => w i*(b i-a i)) (n+1),mul_add]
      exact add_le_add_left ht _
  have hf (n : ℕ) : ∑ i ∈ Finset.range n, w i*a i ≤ ∑ i ∈ Finset.range n, w i*b i := by
    cases n with
    | zero => simp
    | succ n =>
      have hh := he n
      have hh' : 0 ≤ ∑ i ∈ Finset.range (n+1), w i*(b i-a i) :=
        (mul_nonneg (hw n) (hc (n+1))).trans hh
      simp only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] at hh'
      exact hh'
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hprefix :
      ∑ i ∈ Finset.range n, ENNReal.ofReal (w i*a i) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (w i*b i) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (ha i)),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (hb i))]
    exact ENNReal.ofReal_le_ofReal (hf n)
  exact hprefix.trans (ENNReal.sum_le_tsum (Finset.range n))

#print axioms solution
