-- Prove2me | solution 1 for SeveralComplexVariables.isOpen_polydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:20:38.660657+00:00
-- url     : https://prove2.me/submissions/2fac12be-d900-4136-8f52-eefb176764b3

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
theorem _root_.solution {ι : Type*} [Finite ι] (c : ι → ℂ) (r : ι → ℝ) :
    IsOpen (polydiscWithRadii c r) := by
  change IsOpen (Set.pi univ fun i => ball (c i) (r i))
  exact isOpen_set_pi finite_univ (fun _ _ => isOpen_ball)
end SeveralComplexVariables
