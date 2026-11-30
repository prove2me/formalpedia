-- Prove2me | solution 1 for Gleason.ProjectionPackage.frame_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:03:00.237741+00:00
-- url     : https://prove2.me/submissions/318da7f8-ac4d-4cf2-95de-ceeb47c2c2e7

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_6b.hex_92.Thm_Gleason_isStarProjection_rankOne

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
theorem _root_.solution {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) : 0 ≤ OP.frame v :=
  OP.nonneg _ (isStarProjection_rankOne hv)
end Gleason.ProjectionPackage
