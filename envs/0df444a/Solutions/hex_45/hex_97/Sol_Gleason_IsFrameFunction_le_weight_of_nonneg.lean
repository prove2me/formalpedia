-- Prove2me | solution 1 for Gleason.IsFrameFunction.le_weight_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:12:38.363732+00:00
-- url     : https://prove2.me/submissions/4daac236-bad8-43ea-b97d-12f4f2dd2bef

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal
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
theorem _root_.solution (hf : IsFrameFunction ℝ f W)
    (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : f s ≤ W := by
  obtain ⟨t, ht, hst⟩ := exists_unit_orthogonal s
  have h := hf.eq_of_triple (orthonormal_cross hs ht hst)
  have := h0 t ht
  have := h0 _ (norm_cross_of_orthonormal hs ht hst)
  linarith
end Gleason.IsFrameFunction
