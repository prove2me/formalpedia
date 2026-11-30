-- Prove2me | solution 1 for ProbabilityTheory.rnDeriv_dirichletMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:25:44.055216+00:00
-- url     : https://prove2.me/submissions/60f999e2-09d7-47ed-92e9-43a0eafa6b3a

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Theorems.hex_ea.hex_b7.Thm_ProbabilityTheory_measurable_dirichletPdf

set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution {b : ι → ℝ} (_ : b ∈ mvRealBetaDomain) :
    (dirichletMeasure b).rnDeriv stdSimplexMeasure =ᵐ[stdSimplexMeasure]
      dirichletPdf b := by
  rw [dirichletMeasure]
  exact Measure.rnDeriv_withDensity _ (measurable_dirichletPdf b)
end ProbabilityTheory
