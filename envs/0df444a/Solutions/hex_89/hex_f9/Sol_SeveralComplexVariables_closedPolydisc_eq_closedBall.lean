-- Prove2me | solution 1 for SeveralComplexVariables.closedPolydisc_eq_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:06.930078+00:00
-- url     : https://prove2.me/submissions/49befabd-8868-44e7-bc93-8660bb95f7a5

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
theorem _root_.solution {n : ℕ} {c : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R) :
    closedPolydisc c R = closedBall c R :=
  (closedBall_pi c hR).symm
end SeveralComplexVariables
