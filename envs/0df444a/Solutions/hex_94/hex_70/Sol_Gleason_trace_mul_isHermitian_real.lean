-- Prove2me | solution 1 for Gleason.trace_mul_isHermitian_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:24.250722+00:00
-- url     : https://prove2.me/submissions/85e0bde3-92d4-4660-b913-fd7bf2be7471

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (starRingEnd ℂ) ((A * B).trace) = (A * B).trace := by
  calc (starRingEnd ℂ) ((A * B).trace)
      = ((A * B)ᴴ).trace := by rw [starRingEnd_apply, ← Matrix.trace_conjTranspose]
    _ = (B * A).trace := by rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
    _ = (A * B).trace := Matrix.trace_mul_comm _ _
end Gleason
