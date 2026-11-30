-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.convex_nonnegativeCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:58:15.306172+00:00
-- url     : https://prove2.me/submissions/9b9d5e32-a93c-4aef-9003-d199097013b2

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_4e.hex_c0.Thm_Section4_FiniteHalfspace_convex_fullIntersection


set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    Convex ℝ (nonnegativeCoordinates k hkpos hk4) := by
  exact FiniteHalfspace.convex_fullIntersection
    (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
    (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ)))
end Section4.RealForms.FiniteDetermination
