-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.basisAbsSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:43.586796+00:00
-- url     : https://prove2.me/submissions/5e57d2cc-3127-43d4-8941-00b3f92473b4

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k n : ℕ) : 0 ≤ basisAbsSum k n := by
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (basisCoeff k i n)
end Section4.RealForms.EisensteinDomination
