-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_prob_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:58:44.751054+00:00
-- url     : https://prove2.me/submissions/a0648cfb-9559-4d0f-85e2-764b70590237

import Mathlib

set_option autoImplicit false

theorem solution (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    (((b : ℝ) - m + 1) / ((a : ℝ) - m + 1)) ^ m ≤ (b.choose m : ℝ) / (a.choose m : ℝ) := by
  have hdesc : ∀ c : ℕ, m ≤ c → (c.choose m : ℝ) =
      (∏ i ∈ Finset.range m, ((c : ℝ) - i)) / (m.factorial : ℝ) := by
    intro c hc
    have h1 := Nat.descFactorial_eq_factorial_mul_choose c m
    rw [Nat.descFactorial_eq_prod_range] at h1
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [eq_div_iff hf.ne']
    have h2 : ((∏ i ∈ Finset.range m, (c - i) : ℕ) : ℝ) = ∏ i ∈ Finset.range m, ((c : ℝ) - i) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
    rw [← h2, h1]; push_cast; ring
  have hma : m ≤ a := hm.trans hb
  rw [hdesc b hm, hdesc a hma]
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hpos : ∀ i ∈ Finset.range m, (0 : ℝ) < (a : ℝ) - i := by
    intro i hi
    have := Finset.mem_range.mp hi
    have : (i : ℝ) < a := by exact_mod_cast (show i < a by omega)
    linarith
  rw [div_div_div_cancel_right₀ hf.ne', ← Finset.prod_div_distrib]
  rw [show (((b : ℝ) - m + 1) / ((a : ℝ) - m + 1)) ^ m =
      ∏ _i ∈ Finset.range m, (((b : ℝ) - m + 1) / ((a : ℝ) - m + 1)) by
    rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have := Finset.mem_range.mp hi
    have hbm : (m : ℝ) ≤ b := by exact_mod_cast hm
    have hab : (b : ℝ) ≤ a := by exact_mod_cast hb
    apply div_nonneg <;> linarith
  · have hi' := Finset.mem_range.mp hi
    have hbm : (m : ℝ) ≤ b := by exact_mod_cast hm
    have hab : (b : ℝ) ≤ a := by exact_mod_cast hb
    have him : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi'
    have ha1 : (0 : ℝ) < (a : ℝ) - m + 1 := by linarith
    rw [div_le_div_iff₀ ha1 (hpos i hi)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr him)]
