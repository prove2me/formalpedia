-- Prove2me | solution 1 for SeveralComplexVariables.mem_polydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:03:41.978555+00:00
-- url     : https://prove2.me/submissions/b84d6829-a1b2-43ca-94a7-41d0246146ff

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {ι : Type*} {c z : ι → ℂ} {r : ι → ℝ} :
    z ∈ polydiscWithRadii c r ↔ ∀ i, dist (z i) (c i) < r i := by
  simp [polydiscWithRadii, mem_ball]
end SeveralComplexVariables
