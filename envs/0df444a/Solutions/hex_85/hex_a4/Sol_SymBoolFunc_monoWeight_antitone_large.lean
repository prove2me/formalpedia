-- Prove2me | solution 1 for SymBoolFunc.monoWeight_antitone_large
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:03.692333+00:00
-- url     : https://prove2.me/submissions/afec6950-10b4-4821-b9ce-be91aa169b5d

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights

section

namespace SymBoolFunc

open Polynomial Finset

/-- `𝒲` on `[x₀, ∞)` is nonincreasing (the elementary Bernoulli form of the
logarithmic-derivative bound). -/
theorem monoWeight_antitone_large__sol {n D : ℕ} (hn : 0 < n) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n)) {X Y : ℝ} (hX : x₀ ≤ X) (hXY : X ≤ Y) :
    monoWeight n D x₀ Y ≤ monoWeight n D x₀ X := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hX0 : 0 < X := hx₀.trans_le hX
  have hY0 : 0 < Y := hX0.trans_le hXY
  have hmX : max 1 (X / x₀) = X / x₀ := max_eq_right ((one_le_div hx₀).mpr hX)
  have hmY : max 1 (Y / x₀) = Y / x₀ := max_eq_right ((one_le_div hx₀).mpr (hX.trans hXY))
  rw [monoWeight, monoWeight, hmX, hmY]
  have ha : 0 < X ^ 2 := by positivity
  have hab : X ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hX0.le hXY 2
  -- `D ≤ n θ` with `θ = X²/(n²+X²)`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = X ^ 2 / ((n : ℝ) ^ 2 + X ^ 2) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hDθ : (D : ℝ) ≤ n * θ := by
    rw [hθ, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hx₀a : x₀ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hx₀.le hX 2
    have h2 : (D : ℝ) * (2 * n) ≤ x₀ ^ 2 := (le_div_iff₀ (by positivity)).mp hD
    have hDn : (D : ℝ) * 2 ≤ n := by
      have : x₀ ^ 2 ≤ n * n := by nlinarith
      nlinarith
    rcases le_or_gt (X ^ 2) ((n : ℝ) ^ 2) with h | h
    · nlinarith
    · nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Y ^ 2 - X ^ 2) / X ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) ha.le
  -- `(1+s)^D ≤ (1+θ s)^n`
  have key : (1 + s) ^ D ≤ (1 + θ * s) ^ n := by
    have hb1 : (1 + s) ^ θ ≤ 1 + θ * s :=
      rpow_one_add_le_one_add_mul_self (by linarith) hθ0 hθ1
    calc (1 + s) ^ D = (1 + s) ^ (D : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (1 + s) ^ ((n : ℝ) * θ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hDθ
      _ = ((1 + s) ^ θ) ^ n := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ (1 + θ * s) ^ n := pow_le_pow_left₀ (by positivity) hb1 n
  -- translate
  have hY2 : Y ^ 2 = X ^ 2 * (1 + s) := by rw [hs]; field_simp; ring
  have hY3 : 1 + Y ^ 2 / (n : ℝ) ^ 2 = (1 + X ^ 2 / (n : ℝ) ^ 2) * (1 + θ * s) := by
    rw [hθ, hs]; field_simp; ring
  have hmain : (Y ^ 2) ^ D * (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n ≤
      (X ^ 2) ^ D * (1 + Y ^ 2 / (n : ℝ) ^ 2) ^ n := by
    rw [hY3, hY2, mul_pow, mul_pow]
    have h0 : 0 ≤ (X ^ 2) ^ D * (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n := by positivity
    calc (X ^ 2) ^ D * (1 + s) ^ D * (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n
        = ((X ^ 2) ^ D * (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n) * (1 + s) ^ D := by ring
      _ ≤ ((X ^ 2) ^ D * (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n) * (1 + θ * s) ^ n :=
          mul_le_mul_of_nonneg_left key h0
      _ = _ := by ring
  have hsq : ∀ u c : ℝ, 0 ≤ c → ((u / x₀) ^ D * Real.sqrt c ^ n) ^ 2 =
      (u ^ 2) ^ D * c ^ n / (x₀ ^ 2) ^ D := by
    intro u c hc
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm D 2, mul_comm n 2, pow_mul, pow_mul,
      Real.sq_sqrt hc, div_pow, div_pow]
    ring
  have hsqX : Real.sqrt (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n > 0 := by positivity
  have hsqY : Real.sqrt (1 + Y ^ 2 / (n : ℝ) ^ 2) ^ n > 0 := by positivity
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hsqY hsqX]
  have lhs0 : 0 ≤ (Y / x₀) ^ D * Real.sqrt (1 + X ^ 2 / (n : ℝ) ^ 2) ^ n := by positivity
  have rhs0 : 0 ≤ (X / x₀) ^ D * Real.sqrt (1 + Y ^ 2 / (n : ℝ) ^ 2) ^ n := by positivity
  refine (pow_le_pow_iff_left₀ lhs0 rhs0 two_ne_zero).mp ?_
  rw [hsq _ _ (by positivity), hsq _ _ (by positivity)]
  exact div_le_div_of_nonneg_right hmain (by positivity)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.monoWeight_antitone_large__sol := @SymBoolFunc.monoWeight_antitone_large__sol
