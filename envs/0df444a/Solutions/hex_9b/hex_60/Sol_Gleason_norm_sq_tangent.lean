-- Prove2me | solution 1 for Gleason.norm_sq_tangent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:17:01.532938+00:00
-- url     : https://prove2.me/submissions/0d322866-44a3-44b1-a623-504256eccae4

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_06.hex_2a.Thm_Gleason_inner_tangent_tangent

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution (z : ℂ) : ‖tangent e₁ e₂ z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tangent_tangent he, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
end Gleason
