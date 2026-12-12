-- Prove2me | solution 1 for SymBoolFunc.saddle_point_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:58.585882+00:00
-- url     : https://prove2.me/submissions/cd3828f2-f2cb-458a-82dd-c3b0399fcb2b

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Theorems.hex_a7.hex_d6.Thm_SymBoolFunc_choose_mul_pow_le_at_mode

section

namespace SymBoolFunc

open Polynomial Finset

/-- Equation `eq:saddle-point-bounds`. -/
theorem saddle_point_bounds__sol {n t : ℕ} (ht : 1 ≤ t) (htn : 2 * t < n) :
    (1 + (t : ℝ) / (n - t)) ^ n ≤ (n + 1) * n.choose t * ((t : ℝ) / (n - t)) ^ t ∧
    (1 + ((t : ℝ) / (n - t))⁻¹) ^ n ≤
      (n + 1) * n.choose t * (((t : ℝ) / (n - t))⁻¹) ^ (n - t) ∧
    xCoord n (-((t : ℂ) / (n - t))) = ((n - 2 * t : ℕ) : ℂ) ∧
    xCoord n (-((t : ℂ) / (n - t))⁻¹) = -((n - 2 * t : ℕ) : ℂ) := by
  have htn' : t < n := by omega
  have hntR : (0 : ℝ) < n - t := by
    have : (t : ℝ) < n := by exact_mod_cast htn'
    linarith
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set q : ℝ := (t : ℝ) / (n - t) with hq
  have hq0 : 0 < q := div_pos htR hntR
  have first : (1 + q) ^ n ≤ (n + 1) * n.choose t * q ^ t := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    calc ∑ k ∈ range (n + 1), q ^ k * (n.choose k : ℝ)
        ≤ ∑ _k ∈ range (n + 1), (n.choose t : ℝ) * q ^ t := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [mul_comm]
          exact choose_mul_pow_le_at_mode htn' k (by simpa [Nat.lt_succ_iff] using hk)
      _ = (n + 1) * n.choose t * q ^ t := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  refine ⟨first, ?_, ?_, ?_⟩
  · have e : (1 + q⁻¹) ^ n = (q⁻¹) ^ n * (1 + q) ^ n := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have e2 : (q⁻¹) ^ n = (q⁻¹) ^ (n - t) * (q⁻¹) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htn'.le]
    rw [e, e2]
    calc (q⁻¹) ^ (n - t) * (q⁻¹) ^ t * (1 + q) ^ n
        ≤ (q⁻¹) ^ (n - t) * (q⁻¹) ^ t * ((n + 1) * n.choose t * q ^ t) :=
          mul_le_mul_of_nonneg_left first (by positivity)
      _ = (n + 1) * n.choose t * (q⁻¹) ^ (n - t) * ((q⁻¹) ^ t * q ^ t) := by ring
      _ = (n + 1) * n.choose t * (q⁻¹) ^ (n - t) := by
          rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow, mul_one]
  · have hntC : (n : ℂ) - t ≠ 0 := by
      have : ((n - t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n - t ≠ 0)
      rwa [Nat.cast_sub htn'.le] at this
    rw [xCoord, Nat.cast_sub (by omega : 2 * t ≤ n)]
    have h1 : (1 : ℂ) - -((t : ℂ) / (n - t)) = n / (n - t) := by field_simp; ring
    rw [h1]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
    push_cast
    ring
  · have hntC : (n : ℂ) - t ≠ 0 := by
      have : ((n - t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n - t ≠ 0)
      rwa [Nat.cast_sub htn'.le] at this
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    rw [xCoord, Nat.cast_sub (by omega : 2 * t ≤ n), inv_div]
    have h1 : (1 : ℂ) - -(((n : ℂ) - t) / t) = n / t := by field_simp; ring
    rw [h1]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
    push_cast
    ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.saddle_point_bounds__sol := @SymBoolFunc.saddle_point_bounds__sol
