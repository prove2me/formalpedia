-- Prove2me | solution 1 for GlobalTheory.T.two_binomial_ratio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T07:52:23.432184+00:00
-- url     : https://prove2.me/submissions/0fa2ecd4-2d31-4901-816d-690131a26d87

import Mathlib
set_option maxHeartbeats 400000

namespace P2MBin

open Finset

lemma choose_prod (m n : ℕ) :
    ((m + n).choose n : ℝ) * (n.factorial : ℝ) = ∏ i ∈ range n, ((m : ℝ) + 1 + i) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose m n
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h' : ((∏ i ∈ range n, (m + 1 + i : ℕ) : ℕ) : ℝ)
      = ((n.factorial * (m + n).choose n : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  rw [h']
  ring

lemma prod_upper (T k : ℝ) (hT : 0 < T) (hk : 0 ≤ k) (n : ℕ) :
    ∏ i ∈ range n, (T + k + 1 + i) ≤ (∏ i ∈ range n, (T + 1 + i)) * Real.exp (n * k / T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    have hexp : 1 + k / T ≤ Real.exp (k / T) := by linarith [Real.add_one_le_exp (k / T)]
    have e1 : Real.exp (((n + 1 : ℕ) : ℝ) * k / T) = Real.exp (n * k / T) * Real.exp (k / T) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e1]
    have hB : 0 ≤ T + k + 1 + (n : ℝ) := by positivity
    have h1 : T + k + 1 + (n : ℝ) ≤ (T + 1 + n) * Real.exp (k / T) := by
      have h2 : (T + 1 + (n : ℝ)) * (k / T) = k + (1 + n) * k / T := by
        field_simp
        ring
      have h3 : 0 ≤ (1 + (n : ℝ)) * k / T := by positivity
      have h4 : (T + 1 + (n : ℝ)) * (1 + k / T) ≤ (T + 1 + n) * Real.exp (k / T) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      nlinarith
    calc (∏ i ∈ range n, (T + k + 1 + (i : ℝ))) * (T + k + 1 + n)
        ≤ ((∏ i ∈ range n, (T + 1 + (i : ℝ))) * Real.exp (n * k / T)) * (T + k + 1 + n) :=
          mul_le_mul_of_nonneg_right ih hB
      _ ≤ ((∏ i ∈ range n, (T + 1 + (i : ℝ))) * Real.exp (n * k / T)) *
            ((T + 1 + n) * Real.exp (k / T)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

lemma prod_lower (T k : ℝ) (hT : 0 < T) (hk : 0 ≤ k) (n : ℕ) :
    (1 - n * k / T) * ∏ i ∈ range n, (T + k + 1 + i) ≤ ∏ i ∈ range n, (T + 1 + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    have hQ : 0 ≤ ∏ i ∈ range n, (T + k + 1 + (i : ℝ)) := prod_nonneg fun i _ => by positivity
    have hnk : 0 ≤ (n : ℝ) * k / T := by positivity
    have key : (1 - ((n + 1 : ℕ) : ℝ) * k / T) * (T + k + 1 + n)
        ≤ (1 - n * k / T) * (T + 1 + n) := by
      push_cast
      have e : (1 - ((n : ℝ) + 1) * k / T) * (T + k + 1 + n)
          = (1 - n * k / T) * (T + 1 + n) - k * ((T + k + 1 + n) / T - (1 - n * k / T)) := by
        field_simp
        ring
      rw [e]
      have h1 : 1 ≤ (T + k + 1 + (n : ℝ)) / T := by
        rw [le_div_iff₀ hT]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h2 : 0 ≤ (T + k + 1 + (n : ℝ)) / T - (1 - n * k / T) := by linarith
      have h3 : 0 ≤ k * ((T + k + 1 + (n : ℝ)) / T - (1 - n * k / T)) := mul_nonneg hk h2
      linarith
    calc (1 - ((n + 1 : ℕ) : ℝ) * k / T) *
          ((∏ i ∈ range n, (T + k + 1 + (i : ℝ))) * (T + k + 1 + n))
        = ((1 - ((n + 1 : ℕ) : ℝ) * k / T) * (T + k + 1 + n)) *
          ∏ i ∈ range n, (T + k + 1 + (i : ℝ)) := by ring
      _ ≤ ((1 - n * k / T) * (T + 1 + n)) * ∏ i ∈ range n, (T + k + 1 + (i : ℝ)) :=
          mul_le_mul_of_nonneg_right key hQ
      _ = ((1 - n * k / T) * ∏ i ∈ range n, (T + k + 1 + (i : ℝ))) * (T + 1 + n) := by ring
      _ ≤ (∏ i ∈ range n, (T + 1 + (i : ℝ))) * (T + 1 + n) :=
          mul_le_mul_of_nonneg_right ih (by positivity)

lemma exp_seven_elevenths_le_two : Real.exp (7 / 11) ≤ 2 := by
  by_contra hlt0
  have hlt : 2 < Real.exp (7 / 11) := not_le.mp hlt0
  have h11 : Real.exp (7 / 11) ^ 11 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 := pow_lt_pow_left₀ he hpos.le (by norm_num)
  have h2 : (2 : ℝ) ^ 11 < Real.exp (7 / 11) ^ 11 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  have h3 : (2.7182818286 : ℝ) ^ 7 < 2 ^ 11 := by norm_num
  linarith

theorem main : ∀ T n : ℕ, 2 ≤ n → 11 * n ^ 2 ≤ T →
    (T + 3 * n + 10).choose n ≤ 2 * (T + n).choose n ∧
    (1 - (n : ℝ) * (n + 6) / T) * ((T + 2 * n + 6).choose n : ℕ) ≤ ((T + n).choose n : ℕ) := by
  intro T n hn hT
  have hTn : 0 < T := by nlinarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hTn
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hA := choose_prod T n
  have hB : ((T + 2 * n + 6).choose n : ℝ) * (n.factorial : ℝ)
      = ∏ i ∈ range n, ((T : ℝ) + ((n : ℝ) + 6) + 1 + i) := by
    have h := choose_prod (T + n + 6) n
    have e : T + n + 6 + n = T + 2 * n + 6 := by ring
    rw [e] at h
    rw [h]
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  have hC : ((T + 3 * n + 10).choose n : ℝ) * (n.factorial : ℝ)
      = ∏ i ∈ range n, ((T : ℝ) + (2 * (n : ℝ) + 10) + 1 + i) := by
    have h := choose_prod (T + 2 * n + 10) n
    have e : T + 2 * n + 10 + n = T + 3 * n + 10 := by ring
    rw [e] at h
    rw [h]
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hTR : 11 * (n : ℝ) ^ 2 ≤ T := by exact_mod_cast hT
  constructor
  · have hup := prod_upper (T : ℝ) (2 * (n : ℝ) + 10) hTpos (by positivity) n
    have hx : (n : ℝ) * (2 * (n : ℝ) + 10) / T ≤ 7 / 11 := by
      rw [div_le_iff₀ hTpos]
      nlinarith
    have hexp : Real.exp ((n : ℝ) * (2 * (n : ℝ) + 10) / T) ≤ 2 :=
      (Real.exp_le_exp.mpr hx).trans exp_seven_elevenths_le_two
    have hP : 0 ≤ ∏ i ∈ range n, ((T : ℝ) + 1 + i) := prod_nonneg fun i _ => by positivity
    have h1 : ((T + 3 * n + 10).choose n : ℝ) * (n.factorial : ℝ)
        ≤ (2 * ((T + n).choose n : ℝ)) * (n.factorial : ℝ) := by
      rw [hC, mul_assoc 2, hA]
      calc _ ≤ (∏ i ∈ range n, ((T : ℝ) + 1 + i)) * Real.exp ((n : ℝ) * (2 * (n : ℝ) + 10) / T) :=
            hup
        _ ≤ (∏ i ∈ range n, ((T : ℝ) + 1 + i)) * 2 := mul_le_mul_of_nonneg_left hexp hP
        _ = 2 * ∏ i ∈ range n, ((T : ℝ) + 1 + i) := by ring
    have h2 := le_of_mul_le_mul_right h1 hfac
    exact_mod_cast h2
  · have hlow := prod_lower (T : ℝ) ((n : ℝ) + 6) hTpos (by positivity) n
    have h1 : (1 - (n : ℝ) * (n + 6) / T) * (((T + 2 * n + 6).choose n : ℕ) : ℝ) * (n.factorial : ℝ)
        ≤ (((T + n).choose n : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [mul_assoc, hB, hA]
      exact hlow
    exact le_of_mul_le_mul_right h1 hfac

end P2MBin

open NumberField Module

theorem solution : ∀ T n : ℕ, 2 ≤ n → 11 * n ^ 2 ≤ T → (T + 3 * n + 10).choose n ≤ 2 * (T + n).choose n ∧ (1 - (n : ℝ) * (n + 6) / T) * ((T + 2 * n + 6).choose n : ℕ) ≤ ((T + n).choose n : ℕ) :=
  P2MBin.main
