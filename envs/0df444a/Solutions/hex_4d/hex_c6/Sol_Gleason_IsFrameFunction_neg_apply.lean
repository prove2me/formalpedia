-- Prove2me | solution 1 for Gleason.IsFrameFunction.neg_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:12:02.007584+00:00
-- url     : https://prove2.me/submissions/c7da78ad-8389-4509-a886-36e8f9937561

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff
public import Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
public import Theorems.hex_a3.hex_9b.Thm_Gleason_IsFrameFunction_eq_of_triple

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) :
    f (-s) = f s := by
  obtain ⟨t, ht, hst⟩ := exists_unit_orthogonal s
  have h1 := hf.eq_of_triple (orthonormal_cross hs ht hst)
  have h2 := hf.eq_of_triple (p := -s) (q := t) (r := cross s t)
    (orthonormal_triple_iff.mpr ⟨by rw [norm_neg, hs], ht, norm_cross_of_orthonormal hs ht hst,
      by rw [inner_neg_left, hst, neg_zero], by rw [inner_neg_left, inner_cross_left, neg_zero],
      inner_cross_right s t⟩)
  linarith
end Gleason.IsFrameFunction
