-- Prove2me | solution 2 for SeveralComplexVariables.continuous_torusMapWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:33.487311+00:00
-- url     : https://prove2.me/submissions/fad5237e-acf7-4f00-ad09-afd7b396bdfb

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
theorem solution {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) :
    Continuous (torusMap c r) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
