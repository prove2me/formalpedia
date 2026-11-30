-- Prove2me | solution 1 for Gleason.spiral_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:34:24.898835+00:00
-- url     : https://prove2.me/submissions/8f7f9bf8-f0e1-4009-86ea-d327c5ebb23c

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_40.hex_ab.Thm_Gleason_norm_sq_spiral
public import Theorems.hex_76.hex_a4.Thm_Gleason_spiral_succ_mul_conj

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution (z₀ : ℂ) {θ : ℝ} (hcos : 0 < Real.cos θ) (k : ℕ) :
    (spiral z₀ θ (k + 1) * conj (spiral z₀ θ k)).re = ‖spiral z₀ θ k‖ ^ 2 := by
  rw [spiral_succ_mul_conj, norm_sq_spiral hcos]
  have h1 : ((Complex.normSq z₀ : ℝ) : ℂ) * (((Real.cos θ)⁻¹ : ℝ) : ℂ) ^ (2 * k + 1)
      = ((Complex.normSq z₀ * ((Real.cos θ)⁻¹) ^ (2 * k + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.normSq_eq_norm_sq]
  have h2 : (Real.cos θ)⁻¹ ^ (2 * k + 1) * Real.cos θ = (Real.cos θ)⁻¹ ^ (2 * k) := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hcos.ne', mul_one]
  rw [mul_assoc, h2]
end Gleason
