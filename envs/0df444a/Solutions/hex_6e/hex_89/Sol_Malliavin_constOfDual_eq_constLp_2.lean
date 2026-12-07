-- Prove2me | solution 2 for Malliavin.constOfDual_eq_constLp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:30.469784+00:00
-- url     : https://prove2.me/submissions/e79cb83b-b7a5-4f0f-a469-0ef8997305f3

import Definitions.hex_2f.hex_23.Def_Malliavin_TimeDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Recall
import Definitions.hex_80.hex_aa.Def_Malliavin_DualDerivative
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
universe u_1 u_2
open Malliavin
open CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]
omit [CompleteSpace W] [SecondCountableTopology W]
theorem solution (L : StrongDual ℝ W) : constOfDual μ L = constLp μ (ofDual μ L) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
