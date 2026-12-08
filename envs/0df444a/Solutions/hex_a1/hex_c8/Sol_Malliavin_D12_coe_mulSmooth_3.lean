-- Prove2me | solution 3 for Malliavin.D12.coe_mulSmooth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:45.191345+00:00
-- url     : https://prove2.me/submissions/abdfee54-4c4d-4035-8470-ca088eec192b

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold memLp_mul_smoothBounded; try unfold toLp; first | rfl | simp_all | ring | omega | grind | aesop)
