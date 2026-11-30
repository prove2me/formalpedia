-- Prove2me | solution 1 for Gleason.ProjectionPackage.isFrameFunction_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:36.500847+00:00
-- url     : https://prove2.me/submissions/f1772a05-4889-4161-bd2a-f8405dac4c68

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_29.hex_8a.Thm_Gleason_ProjectionPackage_sum_frame_orthonormalBasis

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
theorem _root_.solution : IsFrameFunction ℂ OP.frame 1 :=
  OP.sum_frame_orthonormalBasis
end Gleason.ProjectionPackage
