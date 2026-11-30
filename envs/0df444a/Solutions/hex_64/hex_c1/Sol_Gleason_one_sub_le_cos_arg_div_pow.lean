-- Prove2me | solution 1 for Gleason.one_sub_le_cos_arg_div_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:33:57.910027+00:00
-- url     : https://prove2.me/submissions/bd50d4b7-a802-4104-ae84-cd1281caf63c

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution (u : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    1 - Real.pi ^ 2 / (2 * n) ≤ Real.cos (Complex.arg u / n) ^ n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have habs := Complex.abs_arg_le_pi u
  have hpi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  set a : ℝ := -(Real.pi ^ 2 / (2 * n ^ 2)) with ha
  have ha2 : -2 ≤ a := by
    rw [ha, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith
  have hcos : 1 + a ≤ Real.cos (Complex.arg u / n) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Complex.arg u / n)
    have h2 : (Complex.arg u / n) ^ 2 ≤ Real.pi ^ 2 / n ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (by nlinarith [sq_abs (Complex.arg u), abs_nonneg (Complex.arg u)]) (by positivity)
    rw [ha]
    have : Real.pi ^ 2 / (2 * n ^ 2) = (Real.pi ^ 2 / n ^ 2) / 2 := by ring
    rw [this]
    linarith
  have h0 : 0 ≤ 1 + a := by
    rw [ha, ← sub_eq_add_neg, sub_nonneg, div_le_one (by positivity)]
    nlinarith
  calc 1 - Real.pi ^ 2 / (2 * n) = 1 + n * a := by rw [ha]; field_simp; ring
    _ ≤ (1 + a) ^ n := one_add_mul_le_pow ha2 n
    _ ≤ Real.cos (Complex.arg u / n) ^ n := pow_le_pow_left₀ h0 hcos n
end Gleason
