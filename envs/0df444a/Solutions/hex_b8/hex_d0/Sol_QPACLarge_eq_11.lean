-- Prove2me | solution 1 for QPACLarge.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:56:34.12528+00:00
-- url     : https://prove2.me/submissions/0c48ce28-067d-44f0-b2da-b36723763cee

import Mathlib
import Definitions.hex_76.hex_0c.Def_QPACLarge_rN
import Definitions.hex_af.hex_a7.Def_QPACLarge_mN

open QPACLarge Filter

theorem solution (k : ℕ) (hk : 1 ≤ k) (lam : ℕ → ℝ) (s : ℕ → ℕ) (hpos : ∀ n, 0 < lam n)
    (h9 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ s n)⁻¹ ≤ lam n ∧ lam n ≤ 4 * ((2 : ℝ) ^ s n)⁻¹)
    (hlow : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c * (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ lam n)
    (hup : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, lam n ≤ (n : ℝ) ^ (-(c : ℝ))) :
    (∀ c : ℕ, ∀ᶠ n : ℕ in atTop, (c : ℝ) * Real.log n ≤ mN k n (s n)) ∧
    (∀ c : ℕ, ∀ᶠ n : ℕ in atTop, (c : ℝ) * Real.log n ≤ (n : ℝ) - mN k n (s n)) ∧
    (∀ᶠ n : ℕ in atTop, 1 ≤ mN k n (s n) ∧ mN k n (s n) < n) ∧
    (∀ n : ℕ, (2 : ℝ) ^ mN k n (s n) * (((2 : ℝ) ^ s n)⁻¹) ^ 2 = 16 * (rN k n : ℝ) ^ 3) ∧
    (∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ mN k n (s n) * lam n ^ 2 ≤ 256 * (rN k n : ℝ) ^ 3) ∧
    (∀ n : ℕ, (2 : ℝ) ^ mN k n (s n) * ((2 : ℝ) ^ s n)⁻¹ / rN k n =
      16 * (rN k n : ℝ) ^ 2 / ((2 : ℝ) ^ s n)⁻¹) ∧
    (∀ c : ℕ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ 16 * (rN k n : ℝ) ^ 2 / ((2 : ℝ) ^ s n)⁻¹) := by
  have ℓpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ℓle : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hA : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ c ≤ (2 : ℝ) ^ (s n) ∧ (c : ℝ) * Real.log n ≤ (s n : ℝ) * Real.log 2 := by
    intro c
    filter_upwards [h9, hup c, eventually_ge_atTop 1] with n h1 h2 h3
    have hn : (0 : ℝ) < n := by exact_mod_cast h3
    have h4 : ((2 : ℝ) ^ (s n))⁻¹ ≤ ((n : ℝ) ^ c)⁻¹ := by
      have e : (n : ℝ) ^ (-(c : ℝ)) = ((n : ℝ) ^ c)⁻¹ := by
        rw [Real.rpow_neg hn.le, Real.rpow_natCast]
      rw [← e]
      exact h1.1.trans h2
    have h5 : (n : ℝ) ^ c ≤ (2 : ℝ) ^ (s n) :=
      (inv_le_inv₀ (by positivity) (pow_pos hn c)).mp h4
    refine ⟨h5, ?_⟩
    have h6 := Real.log_le_log (pow_pos hn c) h5
    rwa [Real.log_pow, Real.log_pow] at h6
  have hB : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, (s n : ℝ) * Real.log 2 ≤
      2 * Real.log 2 + (n : ℝ) / 2 * Real.log 2 - c * Real.log n := by
    intro c
    filter_upwards [h9, hlow c, eventually_ge_atTop 1] with n h1 h2 h3
    have hn : (0 : ℝ) < n := by exact_mod_cast h3
    have h4 : (n : ℝ) ^ c * (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ 4 * ((2 : ℝ) ^ (s n))⁻¹ := h2.trans h1.2
    have hp1 : (0 : ℝ) < (n : ℝ) ^ c := pow_pos hn c
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hp3 : (0 : ℝ) < ((2 : ℝ) ^ (s n))⁻¹ := by positivity
    have h5 := Real.log_le_log (mul_pos hp1 hp2) h4
    rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow, Real.log_rpow (by norm_num),
      Real.log_mul (by norm_num) hp3.ne', Real.log_inv, Real.log_pow] at h5
    have h6 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h6] at h5
    linarith
  have hC : ∀ n : ℕ, 2 ≤ n →
      (Nat.clog 2 n : ℝ) * Real.log 2 ≤ Real.log n + Real.log 2 := by
    intro n hn
    have h1 : 2 ^ (Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have hLpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
    have h2 : (2 : ℝ) ^ (Nat.clog 2 n).pred ≤ n := by exact_mod_cast h1.le
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : (((Nat.clog 2 n).pred : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub hLpos]
      simp
    rw [h4] at h3
    linarith
  have hm : ∀ n, ((mN k n (s n) : ℕ) : ℝ) =
      2 * (s n : ℝ) + 3 * (k : ℝ) * (Nat.clog 2 n : ℝ) + 4 := fun n => by
    simp [mN]
  have hr : ∀ n, ((rN k n : ℕ) : ℝ) = (2 : ℝ) ^ (k * Nat.clog 2 n) := fun n => by
    simp [rN]
  have hr1 : ∀ n, (1 : ℝ) ≤ (rN k n : ℝ) := fun n => by
    rw [hr]
    exact one_le_pow₀ (by norm_num)
  have hm2 : ∀ n, (2 : ℝ) ^ (mN k n (s n)) =
      ((2 : ℝ) ^ (s n)) ^ 2 * ((rN k n : ℝ)) ^ 3 * 16 := by
    intro n
    rw [hr, mN]
    have e : 2 * s n + 3 * k * Nat.clog 2 n + 4 = s n * 2 + k * Nat.clog 2 n * 3 + 4 := by ring
    rw [e, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  have h2gen : ∀ c : ℕ, ∀ᶠ n : ℕ in atTop,
      (c : ℝ) * Real.log n ≤ (n : ℝ) - mN k n (s n) := by
    intro c
    filter_upwards [hB (c + 3 * k + 4), eventually_ge_atTop 2] with n h1 h3
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h3
    have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hc := hC n h3
    rw [hm]
    push_cast at h1
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (s n : ℝ) := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (Nat.clog 2 n : ℝ) := ⟨_, rfl⟩
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log 2 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log n := ⟨_, rfl⟩
    rw [← hS, ← hℓ, ← hy] at h1
    rw [← hL, ← hℓ, ← hy] at hc
    rw [← hℓ, ← hy] at hlogn
    rw [← hℓ] at ℓpos ℓle
    rw [← hS, ← hL, ← hy]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hkc := mul_le_mul_of_nonneg_left hc hk0
    have hky : 0 ≤ (k : ℝ) * (y - ℓ) := mul_nonneg hk0 (by linarith)
    have hcy : 0 ≤ (c : ℝ) * y := mul_nonneg hc0 (by linarith)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) - (2 * S + 3 * (k : ℝ) * L + 4) := ⟨_, rfl⟩
    rw [← hx]
    have hxℓ : (c : ℝ) * y ≤ x * ℓ := by
      rw [hx]
      nlinarith
    have hx0 : 0 ≤ x := by
      by_contra h
      push_neg at h
      have := mul_neg_of_neg_of_pos h ℓpos
      linarith
    have := mul_le_mul_of_nonneg_left ℓle hx0
    linarith
  refine ⟨?_, h2gen, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    filter_upwards [hA c] with n h1
    rw [hm]
    have hs0 : (0 : ℝ) ≤ s n := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left ℓle hs0
    have hk0 : (0 : ℝ) ≤ 3 * (k : ℝ) * (Nat.clog 2 n : ℝ) := by positivity
    linarith [h1.2]
  · filter_upwards [h2gen 1, eventually_ge_atTop 2] with n h1 h3
    refine ⟨by unfold mN; omega, ?_⟩
    have h4 : 0 < Real.log n := Real.log_pos (by exact_mod_cast h3)
    rw [Nat.cast_one, one_mul] at h1
    have h5 : ((mN k n (s n) : ℕ) : ℝ) < n := by linarith
    exact_mod_cast h5
  · intro n
    rw [hm2]
    have h0 : (2 : ℝ) ^ (s n) ≠ 0 := by positivity
    field_simp
  · filter_upwards [h9] with n h1
    have h2 : lam n ^ 2 ≤ (4 * ((2 : ℝ) ^ (s n))⁻¹) ^ 2 := pow_le_pow_left₀ (hpos n).le h1.2 2
    have h0 : (2 : ℝ) ^ (s n) ≠ 0 := by positivity
    calc (2 : ℝ) ^ mN k n (s n) * lam n ^ 2
        ≤ (2 : ℝ) ^ mN k n (s n) * (4 * ((2 : ℝ) ^ (s n))⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 256 * (rN k n : ℝ) ^ 3 := by
          rw [hm2]
          field_simp
          ring
  · intro n
    rw [hm2]
    have h0 : (2 : ℝ) ^ (s n) ≠ 0 := by positivity
    have h1 : (rN k n : ℝ) ≠ 0 := by have := hr1 n; positivity
    field_simp
  · intro c
    filter_upwards [hA c] with n h1
    have h2 := hr1 n
    rw [div_inv_eq_mul]
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (s n) := by positivity
    have h4 : (1 : ℝ) ≤ 16 * (rN k n : ℝ) ^ 2 := by nlinarith
    calc (n : ℝ) ^ c ≤ (2 : ℝ) ^ (s n) := h1.1
      _ = 1 * (2 : ℝ) ^ (s n) := by ring
      _ ≤ 16 * (rN k n : ℝ) ^ 2 * (2 : ℝ) ^ (s n) := mul_le_mul_of_nonneg_right h4 h3
