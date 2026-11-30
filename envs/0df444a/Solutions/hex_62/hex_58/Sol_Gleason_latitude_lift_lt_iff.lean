-- Prove2me | solution 1 for Gleason.latitude_lift_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:25:41.444807+00:00
-- url     : https://prove2.me/submissions/92e1ff5e-9b5f-4f26-bc78-87cf052812df

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_42.hex_c8.Thm_Gleason_latitude_lift

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) (hw : ⟪p, w⟫_ℝ = 0) :
    latitude p (lift p w) < latitude p (lift p v) ↔ ‖v‖ < ‖w‖ := by
  rw [latitude_lift hp hv, latitude_lift hp hw, one_div_lt_one_div (by positivity) (by positivity)]
  constructor
  · intro h; nlinarith [norm_nonneg v, norm_nonneg w]
  · intro h; nlinarith [norm_nonneg v, norm_nonneg w]
end Gleason
