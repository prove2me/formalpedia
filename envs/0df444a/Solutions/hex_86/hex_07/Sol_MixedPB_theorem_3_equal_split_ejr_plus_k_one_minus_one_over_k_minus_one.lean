-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_k_one_minus_one_over_k_minus_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:32:33.760563+00:00
-- url     : https://prove2.me/submissions/50d51580-d48a-43a5-a215-88d3927775b6

import Theorems.hex_5f.hex_a0.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_rate_chain_condition

set_option autoImplicit false

namespace MixedPB.T3KGen

/-- `a * t ≤ (1 - a^2)/2` whenever `0 ≤ a ≤ exp (-t)` and `t ≥ 0` (via `t ≤ sinh t`). -/
theorem key_exp (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hat : a ≤ Real.exp (-t)) :
    a ^ 2 + 2 * a * t ≤ 1 := by
  have hs : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht
  rw [Real.sinh_eq] at hs
  set E := Real.exp (-t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hprod : Real.exp t * E = 1 := by rw [hE, ← Real.exp_add]; simp
  have h1 : 2 * t * E ≤ 1 - E ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hat ht]

theorem cond_gen (k : ℕ) (hk : 3 ≤ k) : ∀ u : ℝ, 0 < u →
    (k : ℝ) * u ≤ 1 - 1 / ((k : ℝ) - 1) →
    ∃ m : ℕ, 1 ≤ m ∧
      (1 - 1 / ((k : ℝ) - 1)) - ((k : ℝ) - 1) * u ≤
        (1 - u / ((1 - 1 / ((k : ℝ) - 1)) - ((k : ℝ) - 1) * u)) ^ (m - 1) ∧
      ((m : ℝ) + 1) * u ≤
        1 - (1 - u / ((1 - 1 / ((k : ℝ) - 1)) - ((k : ℝ) - 1) * u)) ^ m := by
  intro u hu hku
  have hK : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set K : ℝ := (k : ℝ) with hKdef
  set d : ℝ := 1 / (K - 1) with hd
  have hK1 : 0 < K - 1 := by linarith
  have hdK : d * (K - 1) = 1 := by rw [hd]; field_simp
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd2 : d ≤ 1 / 2 := by
    rw [hd, div_le_div_iff₀ hK1 (by norm_num)]; linarith
  set a : ℝ := (1 - d) - (K - 1) * u with ha
  have hau : u ≤ a := by rw [ha]; nlinarith
  have ha0 : 0 < a := lt_of_lt_of_le hu hau
  have ha1 : a < 1 := by rw [ha]; nlinarith
  by_cases hhalf : a ≤ 1 / 2
  · refine ⟨1, le_refl _, ?_, ?_⟩
    · simp; linarith
    · simp only [pow_one, Nat.cast_one]
      have : 1 - (1 - u / a) = u / a := by ring
      rw [this, le_div_iff₀ ha0]
      nlinarith
  · push Not at hhalf
    have hu3 : u ≤ 1 / 3 := by nlinarith
    have hua : u < a := by linarith
    set r : ℝ := 1 - u / a with hr
    have hr0 : 0 ≤ r := by
      rw [hr, sub_nonneg, div_le_one ha0]; linarith
    have hr1 : r < 1 := by
      rw [hr]; have : 0 < u / a := div_pos hu ha0; linarith
    have hex : ∃ n : ℕ, r ^ n < a := exists_pow_lt_of_lt_one ha0 hr1
    classical
    set M := Nat.find hex with hM
    have hMspec : r ^ M < a := Nat.find_spec hex
    have hM0 : M ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hMspec; linarith
    obtain ⟨j, hj⟩ : ∃ j, M = j + 1 := Nat.exists_eq_succ_of_ne_zero hM0
    have hjmin : ¬ r ^ j < a := Nat.find_min hex (by omega)
    push Not at hjmin
    refine ⟨j + 1, by omega, by simpa using hjmin, ?_⟩
    rw [← hj]
    -- exponential bound
    set t : ℝ := (j : ℝ) * (u / a) with ht
    have ht0 : 0 ≤ t := by positivity
    have hrexp : r ≤ Real.exp (-(u / a)) := by
      have := Real.add_one_le_exp (-(u / a)); rw [hr]; linarith
    have hrj : r ^ j ≤ Real.exp (-t) := by
      calc r ^ j ≤ Real.exp (-(u / a)) ^ j := pow_le_pow_left₀ hr0 hrexp j
        _ = Real.exp (-t) := by
          rw [← Real.exp_nat_mul, ht]; ring_nf
    have hkey := key_exp a t ha0.le ht0 (le_trans hjmin hrj)
    have hat : a * t = (j : ℝ) * u := by
      rw [ht]; field_simp
    have hsq : 4 * u ≤ (1 - a) ^ 2 := by
      have h1a : 1 - a = d + (K - 1) * u := by rw [ha]; ring
      rw [h1a]
      nlinarith [sq_nonneg (d - (K - 1) * u)]
    have hMc : ((M : ℕ) : ℝ) = (j : ℝ) + 1 := by rw [hj]; push_cast; ring
    rw [hMc]
    nlinarith

end MixedPB.T3KGen

open MixedPB MixedPB.T3KGen in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 3 ≤ k) :
    EJRPlusK I (αE * (1 - 1 / ((k : ℝ) - 1))) k Pstar := by
  have hK : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hγ : 0 < 1 - 1 / ((k : ℝ) - 1) := by
    have : 1 / ((k : ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  exact theorem_3_equal_split_ejr_plus_k_rate_chain_condition I v B_G hBG pre Pstar α αE π b
    hgreedy hequal hprofile hmin hmes k (by omega) _ hγ (cond_gen k hk)
