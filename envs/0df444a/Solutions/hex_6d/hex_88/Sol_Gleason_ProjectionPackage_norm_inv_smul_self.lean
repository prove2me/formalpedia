-- Prove2me | solution 1 for Gleason.ProjectionPackage.norm_inv_smul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:40:59.896929+00:00
-- url     : https://prove2.me/submissions/cfafc4ce-c6c7-4bed-ac09-959e7b9b6422

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne']
end Gleason.ProjectionPackage
