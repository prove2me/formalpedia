-- Prove2me | solution 2 for Malliavin.D12.coe_mulSmooth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:58.03136+00:00
-- url     : https://prove2.me/submissions/4a8eafce-30f9-4ea2-a814-98660e8cf960

import Definitions.hex_80.hex_aa.Def_Malliavin_DualDerivative
import Definitions.hex_48.hex_95.Def_Malliavin_ChainRule
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
open Malliavin
open CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]
variable {G : W → ℝ}
theorem solution (hG : IsSmoothBounded G) (F : D12 μ) :
    (D12.mulSmooth μ hG F : Lp ℝ 2 μ) = (memLp_mul_smoothBounded μ hG F).toLp _ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
