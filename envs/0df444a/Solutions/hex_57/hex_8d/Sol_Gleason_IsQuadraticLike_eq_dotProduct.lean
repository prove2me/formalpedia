-- Prove2me | solution 1 for Gleason.IsQuadraticLike.eq_dotProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:42:24.361598+00:00
-- url     : https://prove2.me/submissions/0084e50c-84be-4aa7-84fb-46e49e36c483

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_76.hex_3b.Thm_Gleason_IsQuadraticLike_sesq_self
public import Theorems.hex_4b.hex_b0.Thm_Gleason_IsQuadraticLike_sesq_eq_dotProduct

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
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) :
    ((q v : ℝ) : ℂ) = star (⇑v) ⬝ᵥ (polarMatrix q *ᵥ (⇑v)) := by
  rw [← hq.sesq_self v, hq.sesq_eq_dotProduct]
end Gleason.IsQuadraticLike
