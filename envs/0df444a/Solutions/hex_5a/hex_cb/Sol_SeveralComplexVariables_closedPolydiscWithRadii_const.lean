-- Prove2me | solution 1 for SeveralComplexVariables.closedPolydiscWithRadii_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:04:16.688385+00:00
-- url     : https://prove2.me/submissions/1abe5f23-0791-4947-850f-3f64dcb16243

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
theorem _root_.solution {ι : Type*} (c : ι → ℂ) (R : ℝ) :
    closedPolydiscWithRadii c (fun _ => R) = closedPolydisc c R := rfl
end SeveralComplexVariables
