-- Prove2me | solution 1 for Gleason.colMatrix_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:26.031002+00:00
-- url     : https://prove2.me/submissions/6baf0c10-267a-415e-9dff-da28e757599f

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}
namespace Gleason
theorem _root_.solution (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (c : Fin k → 𝕜) :
    colMatrix e *ᵥ c = ⇑(∑ i, c i • e i) := by
  ext a
  simp [Matrix.mulVec, dotProduct, mul_comm]
end Gleason
