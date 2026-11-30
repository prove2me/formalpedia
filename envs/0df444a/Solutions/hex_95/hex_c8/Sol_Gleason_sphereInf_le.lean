-- Prove2me | solution 1 for Gleason.sphereInf_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:23:04.723822+00:00
-- url     : https://prove2.me/submissions/7ba24964-571a-42ed-a509-b29ea25e2b48

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_0a.hex_06.Thm_Gleason_bddBelow_sphere

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution {m : ℝ} (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : sphereInf f ≤ f s :=
  csInf_le (bddBelow_sphere hm) ⟨s, mem_sphere_zero_iff_norm.mpr hs, rfl⟩
end Gleason
