-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_explicit_constants
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:07:23.531214+00:00
-- url     : https://prove2.me/submissions/dc011f42-7607-44f3-a817-025b1b7df215

import Theorems.hex_f3.hex_bf.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_log_condition

set_option autoImplicit false

open MixedPB

namespace MixedPB.T3LogConst

/-- `ln(3/10) ≥ -4/3`, i.e. `10/3 ≤ e^{4/3}`. -/
theorem log_three_tenths : -(4 / 3 : ℝ) ≤ Real.log (3 / 10) := by
  have h1 : (17 / 9 : ℝ) ≤ Real.exp (2 / 3) := by
    have := Real.quadratic_le_exp_of_nonneg (x := (2 / 3 : ℝ)) (by norm_num)
    norm_num at this ⊢; linarith
  have h2 : (10 / 3 : ℝ) ≤ Real.exp (4 / 3) := by
    have : Real.exp (4 / 3) = Real.exp (2 / 3) * Real.exp (2 / 3) := by
      rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have h3 : Real.log (10 / 3) ≤ 4 / 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact h2
  have h4 : Real.log (3 / 10) = - Real.log (10 / 3) := by
    rw [← Real.log_inv]; norm_num
  linarith

/-- Condition (C) for `k = 1`, `γ = 3/10`. -/
theorem cond_one : ∀ u : ℝ, 0 < u → ((1 : ℕ) : ℝ) * u ≤ 3 / 10 →
    u ≤ 1 - (3 / 10 - (((1 : ℕ) : ℝ) - 1) * u) +
      (3 / 10 - (((1 : ℕ) : ℝ) - 1) * u) * Real.log (3 / 10 - (((1 : ℕ) : ℝ) - 1) * u) := by
  intro u _ hu
  simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul] at hu ⊢
  have := log_three_tenths
  nlinarith

/-- Condition (C) for `k ≥ 2`, `γ = (k-1)(1 - e^{-1/(k-1)})`. -/
theorem cond_ge_two (k : ℕ) (hk : 2 ≤ k) :
    ∀ u : ℝ, 0 < u →
      (k : ℝ) * u ≤ ((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) →
      u ≤ 1 - (((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) - ((k : ℝ) - 1) * u) +
        (((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) - ((k : ℝ) - 1) * u) *
          Real.log (((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) - ((k : ℝ) - 1) * u) := by
  intro u hu0 hku
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set K : ℝ := (k : ℝ) - 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  set s : ℝ := Real.exp (-1 / K) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hlogs : Real.log s = -1 / K := Real.log_exp _
  set a : ℝ := K * (1 - s) - K * u with ha
  -- a > 0 : a ≥ γ / k > 0
  have hs1 : s < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hK0)
  have hγ0 : 0 < K * (1 - s) := mul_pos hK0 (by linarith)
  have hkK : (k : ℝ) = K + 1 := by rw [hK]; ring
  have ha0 : 0 < a := by
    rw [ha]
    rw [hkK] at hku
    nlinarith
  have h1 : 1 - (a / s)⁻¹ ≤ Real.log (a / s) := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hs0)
  rw [inv_div, Real.log_div ha0.ne' hs0.ne', hlogs] at h1
  have h2 : a - s ≤ a * Real.log a + a / K := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    have e1 : a * (1 - s / a) = a - s := by field_simp
    have e2 : a * (Real.log a - -1 / K) = a * Real.log a + a / K := by ring
    linarith
  have h3 : K * (a - s) ≤ K * (a * Real.log a) + a := by
    have := mul_le_mul_of_nonneg_left h2 hK0.le
    have e : K * (a * Real.log a + a / K) = K * (a * Real.log a) + a := by field_simp
    linarith
  -- goal: u ≤ 1 - a + a log a, where K u = K (1 - s) - a
  have hKu : K * u = K * (1 - s) - a := by rw [ha]; ring
  have : K * u ≤ K * (1 - a + a * Real.log a) := by nlinarith
  exact le_of_mul_le_mul_left this hK0

theorem gamma_le_one (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) ≤ 1 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : 0 < (k : ℝ) - 1 := by linarith
  have h := Real.add_one_le_exp (-1 / ((k : ℝ) - 1))
  have : ((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) ≤
      ((k : ℝ) - 1) * (1 / ((k : ℝ) - 1)) := by
    apply mul_le_mul_of_nonneg_left _ hK0.le
    have e : -1 / ((k : ℝ) - 1) + 1 = 1 - 1 / ((k : ℝ) - 1) := by ring
    linarith
  rwa [mul_one_div_cancel hK0.ne'] at this

theorem gamma_pos (k : ℕ) (hk : 2 ≤ k) :
    0 < ((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : 0 < (k : ℝ) - 1 := by linarith
  have hs1 : Real.exp (-1 / ((k : ℝ) - 1)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hK0)
  exact mul_pos hK0 (by linarith)

end MixedPB.T3LogConst

open MixedPB MixedPB.T3LogConst in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (3 / 10)) 1 Pstar ∧
    ∀ k : ℕ, 2 ≤ k →
      EJRPlusK I (αE * (((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))))) k Pstar := by
  refine ⟨theorem_3_equal_split_ejr_plus_k_log_condition I v B_G hBG pre Pstar α αE π b hgreedy
    hequal hprofile hmin hmes 1 le_rfl (3 / 10) (by norm_num) (by norm_num) cond_one,
    fun k hk => theorem_3_equal_split_ejr_plus_k_log_condition I v B_G hBG pre Pstar α αE π b
      hgreedy hequal hprofile hmin hmes k (by omega) _ (gamma_pos k hk) (gamma_le_one k hk)
      (cond_ge_two k hk)⟩
