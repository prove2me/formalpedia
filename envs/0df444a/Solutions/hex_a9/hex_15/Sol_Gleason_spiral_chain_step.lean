-- Prove2me | solution 1 for Gleason.spiral_chain_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:51:56.300437+00:00
-- url     : https://prove2.me/submissions/ebd3b6a0-5145-47cd-a628-33e362e1a02b

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_de.hex_91.Thm_Gleason_lift_tangent_mem_descent_iff
public import Theorems.hex_df.hex_fd.Thm_Gleason_spiral_ne_zero
public import Theorems.hex_8a.hex_ff.Thm_Gleason_spiral_step

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution {z₀ : ℂ} {θ : ℝ} (hz₀ : z₀ ≠ 0) (hcos : 0 < Real.cos θ) (k : ℕ) :
    lift p (tangent e₁ e₂ (spiral z₀ θ (k + 1)))
      ∈ descent p (lift p (tangent e₁ e₂ (spiral z₀ θ k))) := by
  rw [lift_tangent_mem_descent_iff he (spiral_ne_zero hz₀ hcos k)]
  exact spiral_step z₀ hcos k
end Gleason
