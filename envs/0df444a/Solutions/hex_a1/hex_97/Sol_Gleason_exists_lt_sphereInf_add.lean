-- Prove2me | solution 1 for Gleason.exists_lt_sphereInf_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:05:36.872114+00:00
-- url     : https://prove2.me/submissions/8fee2b47-2183-467c-ba31-4b7fda4673e0

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_0b.hex_e4.Thm_Gleason_sphere_nonempty

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ f u < sphereInf f + δ := by
  obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_csInf_lt (sphere_nonempty (f := f))
    (show sphereInf f < sphereInf f + δ by linarith)
  exact ⟨u, mem_sphere_zero_iff_norm.mp hu, h⟩
end Gleason
