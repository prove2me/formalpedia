-- Prove2me | solution 1 for Gleason.IsFrameFunction.neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:59:17.990564+00:00
-- url     : https://prove2.me/submissions/d85974ab-9422-4776-84ed-a0ae4151dd80

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f g : EuclideanSpace 𝕜 (Fin n) → ℝ} {W W' : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction 𝕜 f W) : IsFrameFunction 𝕜 (fun s => -f s) (-W) :=
  fun b => by rw [Finset.sum_neg_distrib, hf b]
end Gleason.IsFrameFunction
