-- Prove2me | solution 1 for Gleason.ProjectionPackage.p_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:42:23.430937+00:00
-- url     : https://prove2.me/submissions/762cddd4-ae2a-4a9c-8fb7-953d497bfe0d

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage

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
theorem _root_.solution {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) : OP.p P ≤ 1 := by
  have h := OP.additive P (1 - P) hP hP.one_sub hP.mul_one_sub_self
  rw [add_sub_cancel, OP.total_one] at h
  have := OP.nonneg (1 - P) hP.one_sub
  linarith
end Gleason.ProjectionPackage
