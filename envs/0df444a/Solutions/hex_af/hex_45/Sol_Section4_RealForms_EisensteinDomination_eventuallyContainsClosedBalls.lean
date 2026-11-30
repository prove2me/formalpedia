-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.eventuallyContainsClosedBalls
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:23:54.862294+00:00
-- url     : https://prove2.me/submissions/2de6e3fe-d56e-4819-b10f-d13a4e117f72

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Theorems.hex_c0.hex_92.Thm_Section4_RealForms_EisensteinDomination_eventually_nonneg_on_closedBall

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    FiniteHalfspace.EventuallyContainsClosedBalls
      (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
      (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ))) := by
  intro R hR
  filter_upwards [eventually_nonneg_on_closedBall k hkpos hk4 R hR] with n hn
  intro v hv
  exact hn v hv
end Section4.RealForms.EisensteinDomination
