-- Prove2me | solution 1 for GrothendieckBessel.pairCoordinateFinset_snd_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:16:26.082156+00:00
-- url     : https://prove2.me/submissions/2fab0b0a-580f-4e2b-a1db-d10be7db405d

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
    p.2 ∈ pairCoordinateFinset S := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
end GrothendieckBessel
