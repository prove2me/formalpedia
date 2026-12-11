-- Prove2me | solution 1 for family351_ricci_flow_parameter_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T15:13:30.252323+00:00
-- url     : https://prove2.me/submissions/3423e881-ff82-4a3b-b003-b7fb57df6334

import Mathlib

set_option autoImplicit false

namespace Family351

noncomputable def radialExponent (q : ℕ) : ℝ :=
  ((q : ℝ) + 1 - Real.sqrt (((q : ℝ) + 1) * ((q : ℝ) - 7))) / 2

theorem radicand_nonneg (q : ℕ) :
    0 ≤ ((q : ℝ) + 1) * ((q : ℝ) - 7) ↔ 7 ≤ q := by
  rw [mul_nonneg_iff_of_pos_left (by positivity)]
  rw [sub_nonneg]
  exact_mod_cast Iff.rfl

theorem exponent_window (q : ℕ) (hq : 7 ≤ q) :
    2 < radialExponent q ∧ (radialExponent q < 5 / 2 ↔ 12 ≤ q) := by
  have h7 : (7 : ℝ) ≤ q := by exact_mod_cast hq
  let s := Real.sqrt (((q : ℝ) + 1) * ((q : ℝ) - 7))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ((q : ℝ) + 1) * ((q : ℝ) - 7) :=
    Real.sq_sqrt ((radicand_nonneg q).2 hq)
  change 2 < ((q : ℝ) + 1 - s) / 2 ∧
    (((q : ℝ) + 1 - s) / 2 < 5 / 2 ↔ 12 ≤ q)
  have h3 : 0 ≤ (q : ℝ) - 3 := by linarith
  have h4 : 0 ≤ (q : ℝ) - 4 := by linarith
  constructor
  · have hsq : s ^ 2 < ((q : ℝ) - 3) ^ 2 := by rw [hs2]; ring_nf; linarith
    have hlt := (sq_lt_sq₀ hs h3).mp hsq
    linarith
  · have hsiff : (q : ℝ) - 4 < s ↔ (23 : ℝ) < 2 * q := by
      rw [← sq_lt_sq₀ h4 hs, hs2]
      constructor <;> intro h <;> nlinarith only [h]
    constructor
    · intro h
      have h12 := hsiff.mp (by linarith)
      by_contra! hn
      have h11 : (q : ℝ) ≤ 11 := by exact_mod_cast (show q ≤ 11 by omega)
      linarith
    · intro h
      have h12 : (12 : ℝ) ≤ q := by exact_mod_cast h
      have hlt := hsiff.mpr (by linarith)
      linarith

theorem margin_window (q : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q ↔
      C + Real.sqrt (C ^ 2 + 28) < Real.sqrt q) ∧
    (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q → 29 ≤ q) := by
  let s := Real.sqrt (q : ℝ)
  let t := Real.sqrt (C ^ 2 + 28)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = C ^ 2 + 28 := Real.sq_sqrt (by positivity)
  change (0 < ((q : ℝ) - 28) / 2 - C * s ↔ C + t < s) ∧
    (0 < ((q : ℝ) - 28) / 2 - C * s → 29 ≤ q)
  constructor
  · constructor
    · intro h
      have hsc : 0 ≤ s - C := by
        by_contra! hneg
        have hp := mul_nonpos_of_nonneg_of_nonpos hs (show s - 2 * C ≤ 0 by linarith)
        nlinarith only [h, hp, hs2]
      have hsq : t ^ 2 < (s - C) ^ 2 := by nlinarith only [h, hs2, ht2]
      have := (sq_lt_sq₀ ht hsc).1 hsq
      linarith
    · intro h
      have hsc : 0 ≤ s - C := by linarith
      have hsq : t ^ 2 < (s - C) ^ 2 := (sq_lt_sq₀ ht hsc).2 (by linarith)
      nlinarith only [hsq, hs2, ht2]
  · intro h
    have hmul := mul_nonneg hC hs
    have hd : (28 : ℝ) < q := by linarith
    exact_mod_cast hd

theorem cylinder_window (q : ℕ) (hq : 1 ≤ q) :
    (∀ ρ y : ℝ, -4 ≤ ρ → ρ ≤ 0 → -2 ≤ y → y ≤ 2 →
      1 / 2 ≤ Real.sqrt (1 - 2 * ((q : ℝ) - 1) * ρ / q) + y / Real.sqrt q ∧
      Real.sqrt (1 - 2 * ((q : ℝ) - 1) * ρ / q) + y / Real.sqrt q ≤ 7 / 2) ↔ 16 ≤ q := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  let s := Real.sqrt (q : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hq0
  have hs2 : s ^ 2 = (q : ℝ) := Real.sq_sqrt hq0.le
  constructor
  · intro h
    have hh := (h 0 (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    norm_num only [mul_zero, zero_div, sub_zero, Real.sqrt_one] at hh
    change (1 : ℝ) / 2 ≤ 1 + (-2) / s at hh
    have hd : (2 : ℝ) / s ≤ 1 / 2 := by rw [neg_div] at hh; linarith
    have h4 : (4 : ℝ) ≤ s := by have := (div_le_iff₀ hs).1 hd; linarith
    have h16 := (sq_le_sq₀ (show (0 : ℝ) ≤ 4 by norm_num) hs.le).2 h4
    rw [hs2] at h16
    have h16real : (16 : ℝ) ≤ q := by nlinarith only [h16]
    exact_mod_cast h16real
  · intro h ρ y hlo hhi hylo hyhi
    have h16 : (16 : ℝ) ≤ q := by exact_mod_cast h
    have h4 : (4 : ℝ) ≤ s :=
      (sq_le_sq₀ (by norm_num) hs.le).1 (by rw [hs2]; nlinarith only [h16])
    let z := 1 - 2 * ((q : ℝ) - 1) * ρ / q
    have hp : 0 ≤ 2 * ((q : ℝ) - 1) := by linarith
    have hz1 : 1 ≤ z := by
      have := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp hhi) hq0.le
      dsimp [z]
      linarith
    have hprod := mul_le_mul_of_nonneg_left hlo hp
    have hz9 : z ≤ 9 := by
      have hneg : -(8 : ℝ) ≤ 2 * ((q : ℝ) - 1) * ρ / q := (le_div_iff₀ hq0).2 (by linarith)
      dsimp [z]
      linarith
    have hz0 : 0 ≤ z := by linarith
    have hr1 : 1 ≤ Real.sqrt z := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hz1
    have hr3 : Real.sqrt z ≤ 3 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num; exact hz9⟩
    have hyl : -(1 : ℝ) / 2 ≤ y / s := (le_div_iff₀ hs).2 (by linarith)
    have hyu : y / s ≤ (1 : ℝ) / 2 := (div_le_iff₀ hs).2 (by linarith)
    change 1 / 2 ≤ Real.sqrt z + y / s ∧ Real.sqrt z + y / s ≤ 7 / 2
    constructor <;> linarith

end Family351

theorem solution :
    let d := fun q : ℕ =>
      ((q : ℝ) + 1 - Real.sqrt (((q : ℝ) + 1) * ((q : ℝ) - 7))) / 2
    (∀ q : ℕ, 0 ≤ ((q : ℝ) + 1) * ((q : ℝ) - 7) ↔ 7 ≤ q) ∧
    (∀ q : ℕ, 7 ≤ q → 2 < d q ∧ (d q < 5 / 2 ↔ 12 ≤ q)) ∧
    (∀ (q : ℕ) (C : ℝ), 0 ≤ C →
      (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q ↔
        C + Real.sqrt (C ^ 2 + 28) < Real.sqrt q) ∧
      (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q → 29 ≤ q)) ∧
    (∀ q : ℕ, 1 ≤ q →
      ((∀ ρ y : ℝ, -4 ≤ ρ → ρ ≤ 0 → -2 ≤ y → y ≤ 2 →
        let R := Real.sqrt (1 - 2 * ((q : ℝ) - 1) * ρ / q) + y / Real.sqrt q
        1 / 2 ≤ R ∧ R ≤ 7 / 2) ↔ 16 ≤ q)) := by
  exact ⟨Family351.radicand_nonneg, Family351.exponent_window, Family351.margin_window, Family351.cylinder_window⟩
