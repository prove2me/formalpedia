-- Prove2me | solution 1 for Gleason.IsQuadraticLike.polar_smul_real_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:14:51.785423+00:00
-- url     : https://prove2.me/submissions/8ca6cf8b-cebf-4eed-bb6e-129f9c6d287d

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_0d.hex_56.Thm_Gleason_IsQuadraticLike_polar_symm
public import Theorems.hex_40.hex_96.Thm_Gleason_IsQuadraticLike_polar_smul_real

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq
namespace Gleason.IsQuadraticLike
theorem _root_.solution (t : ℝ) (u v : EuclideanSpace ℂ (Fin N)) :
    polar q u (((t : ℝ) : ℂ) • v) = t * polar q u v := by
  rw [hq.polar_symm u (((t : ℝ) : ℂ) • v), hq.polar_smul_real, hq.polar_symm v u]
end Gleason.IsQuadraticLike
