-- Prove2me | solution 1 for Gleason.spiral_end
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:32:17.635628+00:00
-- url     : https://prove2.me/submissions/d9d0fcaf-0316-4ffe-b862-246b420c5d37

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
theorem _root_.solution {z₀ u : ℂ} (hu : ‖u‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    spiral z₀ (Complex.arg u / n) n
      = z₀ * (((Real.cos (Complex.arg u / n))⁻¹ : ℝ) : ℂ) ^ n * u := by
  rw [spiral]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : ((n : ℝ) * (Complex.arg u / n) : ℝ) = Complex.arg u := by field_simp
  rw [this]
  have h := Complex.norm_mul_exp_arg_mul_I u
  rwa [hu, Complex.ofReal_one, one_mul] at h
end Gleason
