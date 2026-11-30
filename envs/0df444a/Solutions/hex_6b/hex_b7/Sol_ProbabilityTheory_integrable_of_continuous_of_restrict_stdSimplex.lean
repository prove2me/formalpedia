-- Prove2me | solution 1 for ProbabilityTheory.integrable_of_continuous_of_restrict_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:17.259693+00:00
-- url     : https://prove2.me/submissions/8d76579f-5e24-45a9-a4bc-7c98b3cfcd74

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination

set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped Classical Topology
public section
noncomputable section
open ProbabilityTheory
open scoped ENNReal
namespace ProbabilityTheory
theorem _root_.solution
    {α : Type*} [Fintype α] {μ : Measure (α → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ.restrict (Convexity.StdSimplex.coordinateSet ℝ α) = μ) {g : (α → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g μ := by
  have hint : IntegrableOn g (Convexity.StdSimplex.coordinateSet ℝ α) μ :=
    hg.continuousOn.integrableOn_compact (Convexity.StdSimplex.isCompact_coordinateSet ℝ α)
  rwa [IntegrableOn, hμ] at hint
end ProbabilityTheory
