-- Prove2me | solution 1 for GrothendieckBessel.moment_constraints_all_nonempty_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:36:35.059929+00:00
-- url     : https://prove2.me/submissions/55cf2f55-9e67-48fe-82ba-d7fe3bd1003c

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_78.hex_32.Thm_GrothendieckBessel_closed_moment_constraints
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    (h : J → J → ℂ)
    (hfinite : ∀ S : Finset (J × J),
      (⋂ p ∈ S, momentConstraint h p.1 p.2).Nonempty) :
    (⋂ p : J × J, momentConstraint h p.1 p.2).Nonempty := by
  exact CompactSpace.iInter_nonempty
    (fun p => closed_moment_constraints h p.1 p.2)
    (by
      intro S
      simpa using hfinite S)
end GrothendieckBessel
