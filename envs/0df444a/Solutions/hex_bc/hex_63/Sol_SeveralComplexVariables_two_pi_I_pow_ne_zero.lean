-- Prove2me | solution 1 for SeveralComplexVariables.two_pi_I_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:11.698605+00:00
-- url     : https://prove2.me/submissions/68ec657a-cfb0-48df-8330-2281a0fde1cc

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
theorem _root_.solution (n : ℕ) : ((2 * π * I : ℂ) ^ n) ≠ 0 :=
  pow_ne_zero _ two_pi_I_ne_zero
end SeveralComplexVariables
