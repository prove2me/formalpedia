-- Prove2me | solution 1 for HopRamsey.lemma_2_ineq_sharp
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:31:27.376594+00:00
-- url     : https://prove2.me/submissions/3e837d18-b368-4d5a-be86-a457a0ef1dd5

import Mathlib
import Definitions.hex_c1.hex_a5.Def_HopRamsey_Fig2Params

open scoped ENNReal

theorem solution (P : HopRamsey.Fig2Params) (hN : 2 ≤ P.N) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ P.L)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    Δ / (P.r Δ ℓ - P.r Δ (ℓ - 1)) * Real.log (2 * (P.mu ℓ : ℝ) / P.delta) ≤
      2 ^ 6 * P.L * Real.logb 2 (P.mu ℓ) := by
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
  set m := P.L - (j + 1) with hm
  have hLpos : (0 : ℝ) < P.L := by exact_mod_cast (show 0 < P.L by omega)
  have hpm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  -- the radius increment
  have hD : P.r Δ (j + 1) - P.r Δ (j + 1 - 1) = Δ / 2 ^ (m + 4) + Δ / (8 * P.L) := by
    simp only [HopRamsey.Fig2Params.r, Nat.add_sub_cancel, HopRamsey.radius, hm]
    ring
  set X := Δ / (P.r Δ (j + 1) - P.r Δ (j + 1 - 1)) with hX
  have ha : 0 < Δ / 2 ^ (m + 4) := by positivity
  have hb : 0 < Δ / (8 * P.L) := by positivity
  have hDpos : 0 < P.r Δ (j + 1) - P.r Δ (j + 1 - 1) := by rw [hD]; linarith
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 8 * P.L := by
    rw [hX, div_le_iff₀ hDpos, hD]
    have : 8 * (P.L : ℝ) * (Δ / (8 * P.L)) = Δ := by field_simp
    nlinarith
  have hX2 : X ≤ 16 * 2 ^ m := by
    rw [hX, div_le_iff₀ hDpos, hD]
    have : 16 * (2 : ℝ) ^ m * (Δ / 2 ^ (m + 4)) = Δ := by
      rw [pow_add]; field_simp; norm_num
    nlinarith
  -- logarithms
  set y := Real.logb 2 ((P.N : ℝ) + 1) with hy
  have hN1 : (3 : ℝ) ≤ (P.N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ P.N := by exact_mod_cast hN
    linarith
  have hy1 : 1 < y := by
    rw [hy, Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    norm_num; linarith
  have hyL : y ≤ 2 ^ P.L := by
    have h1 : Real.logb 2 y ≤ P.L := Nat.le_ceil _
    have h2 : y = (2 : ℝ) ^ Real.logb 2 y := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    rw [h2]
    calc (2 : ℝ) ^ Real.logb 2 y ≤ (2 : ℝ) ^ (P.L : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 ^ P.L := Real.rpow_natCast 2 P.L
  have hlogy : Real.log y ≤ P.L * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hyL
  have hmu : ((P.mu (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ m) := by
    simp [HopRamsey.Fig2Params.mu, hm]
  have hlogmu : Real.log ((P.mu (j + 1) : ℕ) : ℝ) = 2 ^ m * Real.log 2 := by
    rw [hmu, Real.log_pow]; push_cast; ring
  have hlogbmu : Real.logb 2 ((P.mu (j + 1) : ℕ) : ℝ) = 2 ^ m := by
    rw [Real.logb, hlogmu]; field_simp
  have hdelta : P.delta = (y ^ 2)⁻¹ := rfl
  have hL : Real.log (2 * (P.mu (j + 1) : ℝ) / P.delta) =
      Real.log 2 + 2 ^ m * Real.log 2 + 2 * Real.log y := by
    have hmu0 : (0 : ℝ) < (P.mu (j + 1) : ℝ) := by rw [hmu]; positivity
    rw [hdelta, div_inv_eq_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hmu0.ne', Real.log_pow, hlogmu]
    push_cast; ring
  rw [hL, hlogbmu]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hbound : Real.log 2 + 2 ^ m * Real.log 2 + 2 * Real.log y ≤ 1 + 2 ^ m + 2 * P.L := by
    nlinarith
  have hsum0 : 0 ≤ Real.log 2 + 2 ^ m * Real.log 2 + 2 * Real.log y := by
    have : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    positivity
  calc X * (Real.log 2 + 2 ^ m * Real.log 2 + 2 * Real.log y)
      ≤ X * (1 + 2 ^ m + 2 * P.L) := mul_le_mul_of_nonneg_left hbound hX0
    _ = X * (1 + 2 ^ m) + X * (2 * P.L) := by ring
    _ ≤ 8 * P.L * (1 + 2 ^ m) + 16 * 2 ^ m * (2 * P.L) := by
        gcongr
    _ ≤ 2 ^ 6 * P.L * 2 ^ m := by nlinarith
