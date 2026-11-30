-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_smul_real_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:32:47.374185+00:00
-- url     : https://prove2.me/submissions/201edfe4-ff9c-4c19-bd33-38f37c8a6ef1

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_aa.hex_8e.Thm_Gleason_IsQuadraticLike_polar_smul_real_right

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
    sesq q u (((t : ℝ) : ℂ) • v) = (t : ℂ) * sesq q u v := by
  have hcomm : Complex.I • (((t : ℝ) : ℂ) • v) = ((t : ℝ) : ℂ) • (Complex.I • v) :=
    smul_comm _ _ _
  simp only [sesq, hcomm, hq.polar_smul_real_right]
  push_cast
  ring
end Gleason.IsQuadraticLike
