-- Prove2me | solution 1 for Gleason.bddAbove_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:08:13.068424+00:00
-- url     : https://prove2.me/submissions/fc8483b8-0456-44b2-9e3e-1c302eeaa7ae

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
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution {M : ℝ} (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) :
    BddAbove (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hM u (mem_sphere_zero_iff_norm.mp hu)
end Gleason
