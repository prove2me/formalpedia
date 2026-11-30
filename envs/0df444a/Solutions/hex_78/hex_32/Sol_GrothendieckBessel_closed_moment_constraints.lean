-- Prove2me | solution 1 for GrothendieckBessel.closed_moment_constraints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:28:47.417528+00:00
-- url     : https://prove2.me/submissions/1c925629-130b-4050-9078-094e24a3ff75

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_d7.hex_7d.Thm_GrothendieckBessel_momentIntegral_continuous

set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    (h : J → J → ℂ) (j k : J) :
    IsClosed (momentConstraint h j k) := by
  exact isClosed_eq (momentIntegral_continuous j k) continuous_const
end GrothendieckBessel
