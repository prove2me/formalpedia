-- Prove2me | solution 1 for Gleason.exists_sphereSup_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:17:40.037175+00:00
-- url     : https://prove2.me/submissions/349b0df1-ada9-4851-a072-2dc28eff6d5f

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
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ sphereSup f - δ < f u := by
  obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_lt_csSup (sphere_nonempty (f := f))
    (show sphereSup f - δ < sphereSup f by linarith)
  exact ⟨u, mem_sphere_zero_iff_norm.mp hu, h⟩
end Gleason
