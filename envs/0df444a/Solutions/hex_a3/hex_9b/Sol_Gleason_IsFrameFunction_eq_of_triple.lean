-- Prove2me | solution 1 for Gleason.IsFrameFunction.eq_of_triple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:53:45.201446+00:00
-- url     : https://prove2.me/submissions/22e0e7fc-9ae9-4262-a663-49bc764f7df6

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_65.hex_bf.Thm_Gleason_IsFrameFunction_sum_triple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.coe_orthonormalBasisOfTriple

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {p q r : EuclideanSpace ℝ (Fin 3)}
    (h : Orthonormal ℝ ![p, q, r]) : f p + f q + f r = W := by
  have := hf.sum_triple h
  simpa [Fin.sum_univ_three] using this
end Gleason.IsFrameFunction
