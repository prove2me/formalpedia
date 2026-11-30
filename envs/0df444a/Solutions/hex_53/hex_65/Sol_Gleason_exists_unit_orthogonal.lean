-- Prove2me | solution 1 for Gleason.exists_unit_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:05:56.578081+00:00
-- url     : https://prove2.me/submissions/78c4cd83-975d-43cf-8cf3-ad803b9a5946

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_39.hex_8f.Thm_Gleason_exists_unit_orthogonal_pair

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) :
    ∃ t : EuclideanSpace ℝ (Fin 3), ‖t‖ = 1 ∧ ⟪s, t⟫_ℝ = 0 := by
  obtain ⟨w, hw, hsw, -⟩ := exists_unit_orthogonal_pair s s
  exact ⟨w, hw, hsw⟩
end Gleason
