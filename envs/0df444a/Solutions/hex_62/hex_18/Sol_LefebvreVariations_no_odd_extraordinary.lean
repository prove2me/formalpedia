-- Prove2me | solution 1 for LefebvreVariations.no_odd_extraordinary
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T19:36:44.620855+00:00
-- url     : https://prove2.me/submissions/1a1c409e-2d2d-4f38-94a4-4560ef0f91a4

import Mathlib

set_option autoImplicit false

namespace OddAux

open ArithmeticFunction

/-- For odd `n ≥ 9`, the inequality `G (2n) ≤ G n` fails. -/
theorem aux (n : ℕ) (hodd : Odd n) (hn9 : 9 ≤ n)
    (h : ((ArithmeticFunction.sigma 1 (2 * n) : ℕ) : ℝ) /
        (((2 * n : ℕ) : ℝ) * Real.log (Real.log ((2 * n : ℕ) : ℝ))) ≤
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / ((n : ℝ) * Real.log (Real.log n))) : False := by
  have hN : (9 : ℝ) ≤ n := by exact_mod_cast hn9
  have hNpos : (0 : ℝ) < n := by linarith
  -- `σ(2n) = 3 σ(n)` for odd `n`
  have h23 : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply]
    rfl
  have hmul : ArithmeticFunction.sigma 1 (2 * n) = 3 * ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.coprime_two_left.mpr hodd), h23]
  have hS : (0 : ℝ) < ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by
    have h1 : n ≤ ArithmeticFunction.sigma 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self n (by omega))
    have h2 : (n : ℝ) ≤ ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  -- `L = log n ≥ 2`
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hL : 2 ≤ Real.log n := by
    have h1 : Real.log 9 ≤ Real.log n := Real.log_le_log (by norm_num) hN
    have e : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hl2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e2 : Real.log ((2 * n : ℕ) : ℝ) = Real.log 2 + Real.log n := by
    push_cast
    rw [Real.log_mul (by norm_num) hNpos.ne']
  have ha : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
  have hb : 0 < Real.log (Real.log 2 + Real.log n) := Real.log_pos (by linarith)
  -- `2 log (log 2 + L) < 3 log L`
  have key : 2 * Real.log (Real.log 2 + Real.log n) < 3 * Real.log (Real.log n) := by
    have s1 : (Real.log 2 + Real.log n) ^ 2 ≤ (Real.log n + 0.7) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have s2 : (Real.log n + 0.7) ^ 2 < Real.log n ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hL) (sq_nonneg (Real.log n)),
        mul_nonneg (sub_nonneg.2 hL) (sub_nonneg.2 hL)]
    have s : (Real.log 2 + Real.log n) ^ 2 < Real.log n ^ 3 := lt_of_le_of_lt s1 s2
    have hlt := Real.log_lt_log (by positivity) s
    rw [Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt
    linarith
  -- the hypothesis gives the opposite inequality
  rw [hmul, e2] at h
  push_cast at h
  have d1 : 0 < 2 * (n : ℝ) * Real.log (Real.log 2 + Real.log n) :=
    mul_pos (mul_pos two_pos hNpos) hb
  have d2 : 0 < (n : ℝ) * Real.log (Real.log n) := mul_pos hNpos ha
  rw [div_le_div_iff₀ d1 d2] at h
  have h' : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) * (n : ℝ) * (3 * Real.log (Real.log n)) ≤
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) * (n : ℝ) *
        (2 * Real.log (Real.log 2 + Real.log n)) := by
    linear_combination h
  have h'' := le_of_mul_le_mul_left h' (mul_pos hS hNpos)
  linarith

end OddAux

theorem solution :
    let G (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / ((n : ℝ) * Real.log (Real.log n))
    ∀ n : ℕ, Odd n →
      ¬ ((1 < n ∧ ¬ n.Prime) ∧ (∀ p : ℕ, p.Prime → p ∣ n → G (n / p) ≤ G n) ∧
         (∀ k : ℕ, 2 ≤ k → G (k*n) ≤ G n)) := by
  intro G n hodd h
  obtain ⟨⟨h1, hnp⟩, -, hk⟩ := h
  have hn9 : 9 ≤ n := by
    by_contra hlt
    rw [not_le] at hlt
    interval_cases n <;> first | exact absurd hodd (by decide) | exact hnp (by norm_num)
  exact OddAux.aux n hodd hn9 (hk 2 le_rfl)


