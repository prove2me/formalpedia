-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Greedy.greedy_cover_rounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:27.177204+00:00
-- url     : https://prove2.me/submissions/c68a7b87-08cb-451b-8e36-0bfd2a6057da

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (n d m : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) (h : ℕ → ℕ) (h0 : h 0 ≤ m)
    (hstep : ∀ j, h (j + 1) * n ≤ h j * (n - d)) (k : ℕ)
    (hk : (n : ℝ) / d * Real.log (m + 1) < k) : h k = 0 := by
  have hn : 1 ≤ n := le_trans hd hdn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 ≤ 1 - (d : ℝ) / n := by
    rw [sub_nonneg, div_le_one hnR]; exact_mod_cast hdn
  -- geometric decay
  have hdecay : ∀ j, (h j : ℝ) ≤ m * (1 - (d : ℝ) / n) ^ j := by
    intro j
    induction j with
    | zero => simp; exact_mod_cast h0
    | succ j ih =>
      have hs : ((h (j + 1) : ℕ) : ℝ) * n ≤ (h j : ℝ) * ((n : ℝ) - d) := by
        have := hstep j
        have hc : ((n - d : ℕ) : ℝ) = (n : ℝ) - d := by rw [Nat.cast_sub hdn]
        rw [← hc]; exact_mod_cast this
      have hs' : (h (j + 1) : ℝ) ≤ (h j : ℝ) * (1 - (d : ℝ) / n) := by
        have e : (h j : ℝ) * (1 - (d : ℝ) / n) = ((h j : ℝ) * ((n : ℝ) - d)) / n := by
          field_simp
        rw [e, le_div_iff₀ hnR]; exact hs
      calc (h (j + 1) : ℝ) ≤ (h j : ℝ) * (1 - (d : ℝ) / n) := hs'
        _ ≤ m * (1 - (d : ℝ) / n) ^ j * (1 - (d : ℝ) / n) := mul_le_mul_of_nonneg_right ih hq0
        _ = m * (1 - (d : ℝ) / n) ^ (j + 1) := by ring
  have hexp : (1 - (d : ℝ) / n) ^ k ≤ Real.exp (-((d : ℝ) / n) * k) := by
    have := Real.add_one_le_exp (-((d : ℝ) / n))
    calc (1 - (d : ℝ) / n) ^ k ≤ (Real.exp (-((d : ℝ) / n))) ^ k := by
          apply pow_le_pow_left₀ hq0; linarith
      _ = Real.exp (-((d : ℝ) / n) * k) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog : Real.log (m + 1) < (d : ℝ) / n * k := by
    have : (n : ℝ) / d * Real.log (m + 1) * ((d : ℝ) / n) = Real.log (m + 1) := by
      field_simp
    have h2 : (n : ℝ) / d * Real.log (m + 1) * ((d : ℝ) / n) < k * ((d : ℝ) / n) :=
      mul_lt_mul_of_pos_right hk (by positivity)
    linarith
  have hm1 : (0:ℝ) < m + 1 := by positivity
  have hE : Real.exp (-((d : ℝ) / n) * k) < 1 / (m + 1) := by
    rw [one_div, ← Real.exp_log hm1, ← Real.exp_neg, Real.exp_lt_exp]
    linarith
  have hfin : (h k : ℝ) < 1 := by
    calc (h k : ℝ) ≤ m * (1 - (d : ℝ) / n) ^ k := hdecay k
      _ ≤ m * Real.exp (-((d : ℝ) / n) * k) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ m * (1 / (m + 1)) := mul_le_mul_of_nonneg_left hE.le (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one hm1]; linarith
  have : h k < 1 := by exact_mod_cast hfin
  omega
