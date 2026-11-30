-- Prove2me | solution 1 for GrothendieckBessel.pairCoordinateFinset_fst_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:32:30.831669+00:00
-- url     : https://prove2.me/submissions/994185da-d428-4bd7-b1f1-7c6048b857dd

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments

set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [DecidableEq J] {S : Finset (J × J)} {p : J × J}
    (hp : p ∈ S) :
    p.1 ∈ pairCoordinateFinset S := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
end GrothendieckBessel
