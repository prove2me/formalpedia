-- Prove2me | solution 1 for ProbabilityTheory.measurable_simplexNormalize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:29.33365+00:00
-- url     : https://prove2.me/submissions/ce3b9def-ace6-426e-be48-c0cd1f62ac54

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution : Measurable (simplexNormalize (ι := ι)) := by
  unfold simplexNormalize
  fun_prop
end ProbabilityTheory
