-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:47:20.243835+00:00
-- url     : https://prove2.me/submissions/589ea9a5-9166-448f-b542-ad1a14b86389

import Theorems.hex_c3.hex_80.Thm_ExtremalForrelation_Nonadaptive_theorem_3_eq7
import Theorems.hex_c5.hex_79.Thm_ExtremalForrelation_Nonadaptive_solves_imp_tv_ge_third
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm

open Classical
open ExtremalForrelation.Nonadaptive

theorem solution :
    (∀ n : ℕ, 4 ∣ n → ∀ (Q : Finset (V n)) (r : ℕ), 1 ≤ r → r < n / 2 →
      tv (mu Q 0) (mu Q 1) ≤
        2 * (Nat.choose Q.card (r + 2) : ℝ) * (((2 : ℝ) ^ (n / 2))⁻¹) ^ (r + 1) +
          2 * (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 4 ∣ n →
      ∀ (q : ℕ) (A : RandNonadaptiveAlg n q), Solves A →
        (2 : ℝ) ^ ((n : ℝ) / 2 - C * Real.sqrt n) ≤ q) := by
  refine ⟨theorem_3_eq7, 4, by norm_num, 20, ?_⟩
  intro n hn0 hn q A hA
  by_contra hlt
  push Not at hlt
  obtain ⟨ω, hω⟩ := solves_imp_tv_ge_third hn A hA
  have hQq : (A.queries ω).card ≤ q := A.card_le ω
  set c := (A.queries ω).card with hc
  set m := n / 2 with hm_def
  set s0 := Nat.sqrt m with hs0_def
  have hm10 : 10 ≤ m := by omega
  have hs0 : 3 ≤ s0 := Nat.le_sqrt.2 (by omega)
  have hs0m : s0 < m := Nat.sqrt_lt_self (by omega)
  have key := theorem_3_eq7 n hn (A.queries ω) s0 (by omega) hs0m
  rw [← hc] at key
  -- real-number facts
  have hn2 : (n : ℝ) / 2 = (m : ℝ) := by
    have : n = 2 * m := by omega
    rw [this]; push_cast; ring
  set M : ℝ := (2 : ℝ) ^ m with hM
  have hMpos : 0 < M := by positivity
  clear_value M
  set y : ℝ := (2 : ℝ) ^ (-(4 * Real.sqrt n)) with hy
  have hypos : 0 < y := by positivity
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have := Real.sqrt_nonneg (n : ℝ); linarith)
  have hqlt : (q : ℝ) < M * y := by
    have : (2 : ℝ) ^ ((n : ℝ) / 2 - 4 * Real.sqrt n) = M * y := by
      rw [hn2, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast, hM]
    rw [← this]; exact hlt
  have hcq : (c : ℝ) ≤ q := by exact_mod_cast hQq
  have hcMy : (c : ℝ) < M * y := lt_of_le_of_lt hcq hqlt
  have hcM : (c : ℝ) ≤ M := by nlinarith
  -- sqrt facts
  have hmn : (m : ℝ) ≤ n := by
    have : m ≤ n := by omega
    exact_mod_cast this
  have hs0sq : ((s0 : ℝ)) ^ 2 ≤ m := by
    have : s0 * s0 ≤ m := Nat.sqrt_le m
    have : ((s0 * s0 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    push_cast at this; nlinarith
  have hs1sq : (m : ℝ) < ((s0 : ℝ) + 1) ^ 2 := by
    have : m < (s0 + 1) * (s0 + 1) := Nat.lt_succ_sqrt m
    have : (m : ℝ) < (((s0 + 1) * (s0 + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; nlinarith
  have hsqn_s0 : (s0 : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hsqm : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt hmn
  have hsqm1 : Real.sqrt m ≤ (s0 : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; linarith
  have hprod : (m : ℝ) ≤ Real.sqrt n * ((s0 : ℝ) + 1) := by
    have h1 : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt (by positivity)).symm
    rw [h1]
    exact mul_le_mul hsqm hsqm1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- term 2
  have hy_le : y ≤ ((2 : ℝ) ^ s0)⁻¹ ^ 4 := by
    have : y ≤ (2 : ℝ) ^ (-(4 * (s0 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine this.trans (le_of_eq ?_)
    rw [Real.rpow_neg (by norm_num), show (4 * (s0 : ℝ)) = ((4 * s0 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm]
  have hterm2 : 2 * (4 : ℝ) ^ (s0 + 1) * c / M ≤ 1 / 8 := by
    have h1 : 2 * (4 : ℝ) ^ (s0 + 1) * c / M ≤ 2 * (4 : ℝ) ^ (s0 + 1) * y := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ 2 * (4 : ℝ) ^ (s0 + 1) := by positivity
      nlinarith
    refine h1.trans ?_
    have h4 : (4 : ℝ) ^ (s0 + 1) = 4 * ((2 : ℝ) ^ s0) ^ 2 := by
      rw [pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring
    have h2s : (8 : ℝ) ≤ 2 ^ s0 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ s0 := pow_le_pow_right₀ (by norm_num) hs0
    have hp : 0 < (2 : ℝ) ^ s0 := by positivity
    calc 2 * (4 : ℝ) ^ (s0 + 1) * y ≤ 2 * (4 * ((2 : ℝ) ^ s0) ^ 2) * (((2 : ℝ) ^ s0)⁻¹ ^ 4) := by
          rw [h4]; gcongr
      _ = 8 / ((2 : ℝ) ^ s0) ^ 2 := by field_simp; norm_num
      _ ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- term 1
  have hterm1 : 2 * (Nat.choose c (s0 + 2) : ℝ) * (M⁻¹) ^ (s0 + 1) ≤ 1 / 8 := by
    have hch : (Nat.choose c (s0 + 2) : ℝ) ≤ (c : ℝ) ^ (s0 + 2) := by
      exact_mod_cast Nat.choose_le_pow c (s0 + 2)
    have hcy : (c : ℝ) / M ≤ y := by rw [div_le_iff₀ hMpos]; linarith
    have hyp : y ^ (s0 + 1) ≤ M⁻¹ ^ 4 := by
      rw [hM, hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : (2 : ℝ) ^ (-(4 * Real.sqrt n) * ((s0 + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(4 * (m : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; nlinarith
      refine this.trans (le_of_eq ?_)
      rw [Real.rpow_neg (by norm_num), show (4 * (m : ℝ)) = ((m * 4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, inv_pow]
    have hc0 : 0 ≤ (c : ℝ) := by positivity
    have e1 : 2 * (c : ℝ) ^ (s0 + 2) * M⁻¹ ^ (s0 + 1) = 2 * c * (c / M) ^ (s0 + 1) := by
      rw [div_pow, div_eq_mul_inv, ← inv_pow]; ring
    have hM16 : (16 : ℝ) ≤ M := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = M := hM.symm
    calc 2 * (Nat.choose c (s0 + 2) : ℝ) * (M⁻¹) ^ (s0 + 1)
        ≤ 2 * (c : ℝ) ^ (s0 + 2) * M⁻¹ ^ (s0 + 1) := by gcongr
      _ = 2 * c * (c / M) ^ (s0 + 1) := e1
      _ ≤ 2 * M * y ^ (s0 + 1) := by
          gcongr
      _ ≤ 2 * M * (M⁻¹ ^ 4) := by gcongr
      _ = 2 / M ^ 3 := by field_simp
      _ ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hM16 3]
  have : tv (mu (A.queries ω) 0) (mu (A.queries ω) 1) ≤ 1 / 4 := by
    refine key.trans ?_; linarith
  linarith
