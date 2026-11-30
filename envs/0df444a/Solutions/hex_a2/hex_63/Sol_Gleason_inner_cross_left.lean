-- Prove2me | solution 1 for Gleason.inner_cross_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:19:39.633199+00:00
-- url     : https://prove2.me/submissions/d2e451df-f712-47c4-9fc7-467335bae63e

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, cross x y⟫_ℝ = 0 := by
  rw [real_inner_eq_dotProduct, coe_cross, dot_self_cross]
end Gleason
