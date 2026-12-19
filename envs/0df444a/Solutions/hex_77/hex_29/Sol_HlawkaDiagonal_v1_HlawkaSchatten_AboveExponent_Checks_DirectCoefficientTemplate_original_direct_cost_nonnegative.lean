-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.original_direct_cost_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:57:01.027117+00:00
-- url     : https://prove2.me/submissions/6a9b512e-c75a-4284-a527-b346d7a5027d

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments
import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_50.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectAllocation
import Definitions.hex_06.hex_5d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientFrame
import Definitions.hex_7e.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientMathematics
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_7a.hex_dc.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectUniformCurvature
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Definitions.hex_55.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
import Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
import Definitions.hex_eb.hex_37.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairVectors
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_ac.hex_54.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferencePairBinding
import Definitions.hex_c4.hex_ec.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferenceUnit
import Definitions.hex_e8.hex_d7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Reflection
import Definitions.hex_73.hex_e6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SkewSupport
import Definitions.hex_8a.hex_4a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SmallPairUnitPhysical
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_48.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_abs_rpow_eq_linear_add_powerRemainder
import Theorems.hex_00.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_continuous_powerRemainder
import Theorems.hex_a7.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedChordMoment
import Theorems.hex_da.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_antitone
import Theorems.hex_98.hex_24.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_monotone
import Theorems.hex_0b.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_checked_guard_lower
import Theorems.hex_23.hex_5f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_direct_guard_value
import Theorems.hex_dc.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_direct_values_enclosed
import Theorems.hex_db.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_749
import Theorems.hex_2a.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_752
import Theorems.hex_af.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_753
import Theorems.hex_77.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_normalized_model
import Theorems.hex_b9.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_boundsAt_take
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
import Theorems.hex_83.hex_86.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_102
import Theorems.hex_71.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_11
import Theorems.hex_f3.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_22
import Theorems.hex_3a.hex_9e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_47
import Theorems.hex_7c.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_56
import Theorems.hex_15.hex_50.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_cyclic_coordinate_quadratic
import Theorems.hex_2c.hex_68.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_comparison_energy_coupling
import Theorems.hex_a8.hex_2f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCoordinates_powerSum
import Theorems.hex_62.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCoordinates_smul
import Theorems.hex_73.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCoordinates_support
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_ee.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairReference_norm
import Theorems.hex_6d.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_nonneg
import Theorems.hex_43.hex_08.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_of_unit_smul
import Theorems.hex_a8.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_unit_large_pair_sq_le
import Theorems.hex_97.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_unit_small_pair_sq_le
import Theorems.hex_4f.hex_a6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_pair_cyclic_coordinates
import Theorems.hex_48.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_pair_length
import Theorems.hex_8a.hex_ba.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_pair_rows
import Theorems.hex_d5.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_rows
import Theorems.hex_ae.hex_8f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_total
import Theorems.hex_64.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_physical_curvature_length_transfer
import Theorems.hex_d3.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveReferenceUnit_data
import Theorems.hex_d1.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_projected_physical_energy
import Theorems.hex_82.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reflectCoordinate_powerSum
import Theorems.hex_08.hex_b2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reflectCoordinate_smul
import Theorems.hex_51.hex_65.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reflectCoordinate_support
import Theorems.hex_da.hex_c5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_integral
import Theorems.hex_c3.hex_0c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_scale
import Theorems.hex_59.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_zero_left
import Theorems.hex_27.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sum_skewPowerRemainder_eq_unitDefects
import Theorems.hex_2c.hex_42.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_totalReferenceUnit_data
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set
private theorem skewPowerRemainder_positive_chord {p x y : ℝ}
    (hp : 2 < p) (hx : 0 ≤ x) (hy : 0 < y) (v : ℝ) :
    skewPowerRemainder p v x y = (p - 1) * y ^ (p - 2) *
      signedChordMoment v (p - 2) 0 (1 - x / y) := by
  have hratio : 0 ≤ x / y := div_nonneg hx hy.le
  have hunit : skewPowerRemainder p v (x / y) 1 =
      (p - 1) * signedChordMoment v (p - 2) 0 (1 - x / y) := by
    rw [skewPowerRemainder_integral hp]
    unfold signedChordMoment
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hn : 0 ≤ 1 + t * (x / y - 1) := by
      nlinarith [mul_nonneg ht.1 hratio, ht.2]
    dsimp only
    rw [abs_of_nonneg hn, show 1 + t * (x / y - 1) = 1 - t * (1 - x / y) by ring]
    simp only [pow_zero, mul_one]
  have hxdiv : y * (x / y) = x :=
    (mul_comm y (x / y)).trans (div_mul_cancel₀ x hy.ne')
  calc
    skewPowerRemainder p v x y = skewPowerRemainder p v (y * (x / y)) (y * 1) := by
      rw [hxdiv, mul_one]
    _ = y ^ (p - 2) * skewPowerRemainder p v (x / y) 1 :=
      skewPowerRemainder_scale hp hy.le v (x / y) 1
    _ = _ := by rw [hunit]; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private noncomputable def Hfixed (ep X Y : ℝ) : ℝ :=
  (X^ep-Y^ep-ep*Y^(ep-1)*(X-Y))/(ep*(X-Y)^2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private noncomputable def directValue (p v Y e E : ℝ) : ℝ :=
  min ((p-1-v)*Y^(p-2)/p)
    ((p-1)*(Hfixed E 1 Y/(E-1)-v*Hfixed e Y 1/(e-1)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_128 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v128 B thetaQ p tau mu = ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
  norm_num [v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_149 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v149 B thetaQ p tau mu = 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50))*(p-2) := by
  norm_num [v149, v148, v147, v146, v145, v144, v143, v142, v141, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_253 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v253 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 47) (lo B 0) (hi B 0)) := by
  norm_num [v253, v252, v251, v250, v249, v248, v247, v246, v245, v244, v243, v242, v241, v240, v239, v238, v237, v236, v235, v234, v233, v232, v231, v230, v229, v228, v227, v226, v225, v224, v223, v222, v221, v220, v219, v218, v217, v216, v215, v214, v213, v212, v211, v210, v209, v208, v207, v206, v205, v204, v203, v202, v201, v200, v199, v198, v197, v196, v195, v194, v193, v192, v191, v190, v189, v188, v187, v186, v185, v184, v183, v182, v181, v180, v179, v178, v177, v176, v175, v174, v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, v162, v161, v160, v159, v158, v157, v156, v155, v154, v153, v152, v151, v150, v136, v135, v133, v132, v131, v130, v129, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> first | rfl | (left; congr 1 <;> ring) | (left; left; congr 1 <;> ring) | (congr 1 <;> ring)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_373 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v373 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 22) (lo B 0) (hi B 0)) := by
  norm_num [v373, v372, v371, v370, v369, v368, v367, v366, v365, v364, v363, v362, v361, v360, v359, v358, v357, v356, v355, v354, v353, v352, v351, v350, v349, v348, v347, v346, v345, v344, v343, v342, v341, v340, v339, v338, v337, v336, v335, v334, v333, v332, v331, v330, v329, v328, v327, v326, v325, v324, v323, v322, v321, v320, v319, v318, v317, v316, v315, v314, v313, v312, v311, v310, v309, v308, v307, v306, v305, v304, v303, v302, v301, v300, v299, v298, v297, v296, v295, v294, v293, v292, v291, v290, v289, v288, v287, v286, v285, v284, v283, v282, v281, v280, v279, v278, v277, v276, v275, v274, v273, v272, v271, v270, v256, v255, v133, v132, v131, v130, v129, v128, v127, v126, v125, v124, v123, v122, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> first | rfl | (left; congr 1 <;> ring) | (left; left; congr 1 <;> ring) | (congr 1 <;> ring)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_380 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v380 B thetaQ p tau mu = ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) := by
  norm_num [v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_401 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v401 B thetaQ p tau mu = 2-((thetaQ:ℝ)*(normalizedModel p tau mu).nStar)*(p-2) := by
  norm_num [v401, v400, v399, v398, v397, v396, v395, v394, v393, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_505 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v505 B thetaQ p tau mu = (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 47) (lo B 0) (hi B 0)) := by
  norm_num [v505, v504, v503, v502, v501, v500, v499, v498, v497, v496, v495, v494, v493, v492, v491, v490, v489, v488, v487, v486, v485, v484, v483, v482, v481, v480, v479, v478, v477, v476, v475, v474, v473, v472, v471, v470, v469, v468, v467, v466, v465, v464, v463, v462, v461, v460, v459, v458, v457, v456, v455, v454, v453, v452, v451, v450, v449, v448, v447, v446, v445, v444, v443, v442, v441, v440, v439, v438, v437, v436, v435, v434, v433, v432, v431, v430, v429, v428, v427, v426, v425, v424, v423, v422, v421, v420, v419, v418, v417, v416, v415, v414, v413, v412, v411, v410, v409, v408, v407, v406, v405, v404, v403, v402, v388, v387, v385, v384, v383, v382, v381, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> first | rfl | (left; congr 1 <;> ring) | (left; left; congr 1 <;> ring) | (congr 1 <;> ring)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_625 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v625 B thetaQ p tau mu = (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 22) (lo B 0) (hi B 0)) := by
  norm_num [v625, v624, v623, v622, v621, v620, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v606, v605, v604, v603, v602, v601, v600, v599, v598, v597, v596, v595, v594, v593, v592, v591, v590, v589, v588, v587, v586, v585, v584, v583, v582, v581, v580, v579, v578, v577, v576, v575, v574, v573, v572, v571, v570, v569, v568, v567, v566, v565, v564, v563, v562, v561, v560, v559, v558, v557, v556, v555, v554, v553, v552, v551, v550, v549, v548, v547, v546, v545, v544, v543, v542, v541, v540, v539, v538, v537, v536, v535, v534, v533, v532, v531, v530, v529, v528, v527, v526, v525, v524, v523, v522, v508, v507, v385, v384, v383, v382, v381, v380, v379, v378, v377, v376, v375, v374, v121, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> first | rfl | (left; congr 1 <;> ring) | (left; left; congr 1 <;> ring) | (congr 1 <;> ring)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_626 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v626 B thetaQ p tau mu = (thetaQ:ℝ) := by
  norm_num [v626, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_642 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v642 B thetaQ p tau mu = 2-(thetaQ:ℝ)*(p-2) := by
  norm_num [v642, v641, v640, v639, v638, v637, v636, v635, v634, v626, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_746 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v746 B thetaQ p tau mu = mu*(directValue p (thetaQ:ℝ) (lo B 11) (lo B 0) (hi B 0)) := by
  norm_num [v746, v745, v744, v743, v742, v741, v740, v739, v738, v737, v736, v735, v734, v733, v732, v731, v730, v729, v728, v727, v726, v725, v724, v723, v722, v721, v720, v719, v718, v717, v716, v715, v714, v713, v712, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v698, v697, v696, v695, v694, v693, v692, v691, v690, v689, v688, v687, v686, v685, v684, v683, v682, v681, v680, v679, v678, v677, v676, v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v648, v647, v646, v645, v644, v643, v629, v628, v626, lo, hi, Hfixed, directValue, prefixBounds,
    ProjectedCoefficientTemplate.v103, ProjectedCoefficientTemplate.v104,
    ProjectedCoefficientTemplate.base_56, ProjectedCoefficientTemplate.base_102,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> first | rfl | (left; congr 1 <;> ring) | (left; left; congr 1 <;> ring) | (congr 1 <;> ring)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_253 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 253) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 47) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 253 (by change 253 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 253) (v253 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 253 (by decide), model_253] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_373 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 373) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50))*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar/(19/50)) (lo B 22) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 373 (by change 373 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 373) (v373 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 373 (by decide), model_373] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_505 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 505) (let B := actualBounds nodes; (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 47) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 505 (by change 505 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 505) (v505 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 505 (by decide), model_505] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_625 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 625) (let B := actualBounds nodes; (normalizedModel p tau mu).A*(directValue p ((thetaQ:ℝ)*(normalizedModel p tau mu).nStar) (lo B 22) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 625 (by change 625 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 625) (v625 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 625 (by decide), model_625] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_746 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 746) (let B := actualBounds nodes; mu*(directValue p (thetaQ:ℝ) (lo B 11) (lo B 0) (hi B 0))) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 746 (by change 746 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 746) (v746 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 746 (by decide), model_746] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_749 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 749) (let B := actualBounds nodes; min (lo B 253) (lo B 505)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 749 (by change 749 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 749) (v749 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 749 (by decide), model_749] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_752 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 752) (let B := actualBounds nodes; min (lo B 373) (lo B 625)) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 752 (by change 752 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 752) (v752 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 752 (by decide), model_752] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_753 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 753) (let B := actualBounds nodes; lo B 746) := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 753 (by change 753 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 753) (v753 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes 754 753 (by decide), model_753] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem exponent_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt nodes 0) p := by
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 0 (by change 0 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 0) p at hb
  rwa [boundsAt_take nodes 754 0 (by decide)] at hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_base_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t + t * x / y := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hm : 0 < t * x / y := div_pos (mul_pos htp hx) hy
  linarith [ht.2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_continuous (p v : ℝ) (hp : 2 < p) :
    Continuous (fun xy : ℝ × ℝ => skewPowerRemainder p v xy.1 xy.2) := by
  exact (continuous_powerRemainder hp).sub
    (continuous_const.mul ((continuous_powerRemainder hp).comp continuous_swap))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_deriv_first {p x y : ℝ} (hp : 2 < p) (hx : 0 < x)
    (hy : 0 < y) (v : ℝ) :
    HasDerivAt (fun u => skewPowerRemainder p v u y)
      (((p - 1) * y ^ (p - 2) * (p - 2) / y) *
        signedChordMoment v (p - 3) 1 (1 - x / y)) x := by
  have hz : 1 - x / y < 1 := by linarith [div_pos hx hy]
  have hd := (hasDerivAt_signedChordMoment v (p - 2) 0 hz).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const y))
  have hD := hd.const_mul ((p - 1) * y ^ (p - 2))
  have hEq : (fun u => skewPowerRemainder p v u y) =ᶠ[𝓝 x]
      (fun u => (p - 1) * y ^ (p - 2) * signedChordMoment v (p - 2) 0 (1 - u / y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
    exact skewPowerRemainder_positive_chord hp hu.le hy v
  convert! hD.congr_of_eventuallyEq hEq using 1 <;>
    simp only [show p - 2 - 1 = p - 3 by ring, Nat.zero_add, Nat.cast_one] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_moment_order {r x₁ x₂ y v : ℝ}
    (hr : 0 ≤ r) (hx₁ : 0 < x₁) (hx₂ : x₁ < x₂) (hy : 0 < y) (hv : 0 ≤ v) :
    signedChordMoment v r 1 (1 - x₂ / y) ≤
      ((1 - 1 / (1 + v) + (1 / (1 + v)) * x₂ / y) /
       (1 - 1 / (1 + v) + (1 / (1 + v)) * x₁ / y)) ^ r *
        signedChordMoment v r 1 (1 - x₁ / y) := by
  let B (x t : ℝ) := 1 - t + t * x / y
  let W (t : ℝ) := (1 - (1 + v) * t) * t * (B x₁ t) ^ r
  let h (t : ℝ) := (B x₂ t / B x₁ t) ^ r
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 := by
    constructor
    · exact one_div_pos.mpr hvp
    · exact (div_le_one hvp).mpr (by linarith)
  have hb₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < B x₁ t := direct_base_pos hx₁ hy ht
  have hb₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < B x₂ t :=
    direct_base_pos (lt_trans hx₁ hx₂) hy ht
  have hW : ContinuousOn W (Icc (0 : ℝ) 1) := by
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_id).continuousOn.mul
      (((continuous_const.sub continuous_id).add ((continuous_id.mul continuous_const).div_const y)).continuousOn.rpow_const
        (fun t ht => Or.inl (hb₁ t ht).ne'))
  have hh : ContinuousOn h (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.rpow_const
    · exact (((continuous_const.sub continuous_id).add ((continuous_id.mul continuous_const).div_const y)).continuousOn.div
        (((continuous_const.sub continuous_id).add ((continuous_id.mul continuous_const).div_const y)).continuousOn)
        (fun t ht => (hb₁ t ht).ne'))
    · intro t ht
      exact Or.inl (div_pos (hb₂ t ht) (hb₁ t ht)).ne'
  have hmono : MonotoneOn h (Ioc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply Real.rpow_le_rpow (div_pos (hb₂ s (Ioc_subset_Icc_self hs))
      (hb₁ s (Ioc_subset_Icc_self hs))).le _ hr
    apply (div_le_div_iff₀ (hb₁ s (Ioc_subset_Icc_self hs)) (hb₁ t (Ioc_subset_Icc_self ht))).mpr
    have hdiff : 0 ≤ (t - s) * (x₂ / y - x₁ / y) :=
      mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr ((div_le_div_iff_of_pos_right hy).mpr hx₂.le))
    dsimp only [B]
    simp only [div_eq_mul_inv] at hdiff ⊢
    nlinarith only [hdiff]
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    have hs : 0 ≤ 1 - (1 + v) * t := by
      have := (lt_div_iff₀ hvp).mp ht.2
      nlinarith
    exact mul_nonneg (mul_nonneg hs ht.1.le) (Real.rpow_nonneg (hb₁ t ⟨ht.1.le, le_trans ht.2.le hc.2⟩).le _)
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    have hs : 1 - (1 + v) * t ≤ 0 := by
      have := (div_lt_iff₀ hvp).mp ht.1
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hs (le_trans hc.1.le ht.1.le))
      (Real.rpow_nonneg (hb₁ t ⟨le_trans hc.1.le ht.1.le, ht.2.le⟩).le _)
  have hi := integral_sign_change_monotone hc hleft hright hmono
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hW)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hW.mul hh))
  have heq (x : ℝ) : signedChordMoment v r 1 (1 - x / y) =
      ∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * t * (B x t) ^ r := by
    unfold signedChordMoment
    apply intervalIntegral.integral_congr
    intro t _ht
    dsimp only [B]
    rw [pow_one, show 1 - t * (1 - x / y) = 1 - t + t * x / y by ring]
  have hprod : (∫ t in (0 : ℝ)..1, W t * h t) = signedChordMoment v r 1 (1 - x₂ / y) := by
    rw [heq]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only [W, h]
    rw [Real.div_rpow (hb₂ t ht).le (hb₁ t ht).le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (hb₁ t ht) r)]
  rw [hprod, ← heq x₁] at hi
  exact hi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_first_endpoint_min {p x y v : ℝ}
    (hp : 3 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1) (hy : 0 < y) (hv : 0 ≤ v) :
    min (skewPowerRemainder p v 0 y) (skewPowerRemainder p v 1 y) ≤
      skewPowerRemainder p v x y := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : x = 1
  · simp [hx1]
  have hxP : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hxL : x < 1 := lt_of_le_of_ne hx.2 hx1
  let f (u : ℝ) := skewPowerRemainder p v u y
  let C (u : ℝ) := (p - 1) * y ^ (p - 2) * (p - 2) / y
  let d (u : ℝ) := C u * signedChordMoment v (p - 3) 1 (1 - u / y)
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hposC (u : ℝ) : 0 < C u := by dsimp only [C]; positivity
  have hcont : Continuous f := (direct_continuous p v (by linarith)).comp (continuous_id.prodMk continuous_const)
  by_contra hf
  have hleft : f x < f 0 := lt_of_lt_of_le (lt_of_not_ge hf) (min_le_left _ _)
  have hright : f x < f 1 := lt_of_lt_of_le (lt_of_not_ge hf) (min_le_right _ _)
  obtain ⟨u, hu, hud⟩ := exists_hasDerivAt_eq_slope f d hxP
    (hcont.continuousOn) (fun t ht => direct_deriv_first (by linarith) ht.1 hy v)
  obtain ⟨z, hz, hzd⟩ := exists_hasDerivAt_eq_slope f d hxL
    (hcont.continuousOn) (fun t ht => direct_deriv_first (by linarith) (lt_trans hxP ht.1) hy v)
  have hdu : d u < 0 := by rw [hud]; exact div_neg_of_neg_of_pos (sub_neg.mpr hleft) (by simpa using hxP)
  have hdz : 0 < d z := by rw [hzd]; exact div_pos (sub_pos.mpr hright) (sub_pos.mpr hxL)
  have hmu : signedChordMoment v (p - 3) 1 (1 - u / y) < 0 := by
    by_contra hn
    have hm := mul_nonneg (hposC u).le (le_of_not_gt hn)
    exact (not_le_of_gt hdu) hm
  have hmz : 0 < signedChordMoment v (p - 3) 1 (1 - z / y) :=
    (mul_pos_iff_of_pos_left (hposC z)).mp hdz
  have hcomp := direct_moment_order (by linarith : 0 ≤ p - 3) hu.1
    (lt_trans hu.2 hz.1) hy hv
  have hc := direct_base_pos hu.1 hy
    (show 1 / (1 + v) ∈ Icc (0 : ℝ) 1 from
      ⟨(one_div_pos.mpr (by linarith : 0 < 1 + v)).le,
       (div_le_one (by linarith : 0 < 1 + v)).mpr (by linarith)⟩)
  have hc' := direct_base_pos (lt_trans hxP hz.1) hy
    (show 1 / (1 + v) ∈ Icc (0 : ℝ) 1 from
      ⟨(one_div_pos.mpr (by linarith : 0 < 1 + v)).le,
       (div_le_one (by linarith : 0 < 1 + v)).mpr (by linarith)⟩)
  have hnegative := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (div_pos hc' hc) (p - 3)) hmu
  linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_beta_value {r : ℝ} (hr : 0 ≤ r) (v : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * (1 - t) * t ^ r) =
      (2 - v * (r + 1)) / ((r + 1) * (r + 2) * (r + 3)) := by
  have hI (a : ℝ) (ha : 0 ≤ a) : IntervalIntegrable (fun t : ℝ => t ^ a) MeasureTheory.volume 0 1 :=
    (continuous_id.rpow_const (fun _ => Or.inr ha)).intervalIntegrable _ _
  have hV (a : ℝ) (ha : 0 ≤ a) : (∫ t in (0 : ℝ)..1, t ^ a) = 1 / (a + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < a)), Real.one_rpow,
      Real.zero_rpow (ne_of_gt (by linarith : 0 < a + 1)), sub_zero]
  have heq : (∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * (1 - t) * t ^ r) =
      ∫ t in (0 : ℝ)..1, t ^ r - (2 + v) * t ^ (r + 1) + (1 + v) * t ^ (r + 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    rw [Real.rpow_add ht.1, Real.rpow_add ht.1, Real.rpow_one, Real.rpow_two]
    ring
  rw [heq, intervalIntegral.integral_add
    ((hI r hr).sub ((hI (r + 1) (by linarith)).const_mul (2 + v)))
    ((hI (r + 2) (by linarith)).const_mul (1 + v)),
    intervalIntegral.integral_sub (hI r hr) ((hI (r + 1) (by linarith)).const_mul (2 + v)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hV r hr, hV (r + 1) (by linarith), hV (r + 2) (by linarith)]
  field_simp [ne_of_gt (by linarith : 0 < r + 1), ne_of_gt (by linarith : 0 < r + 2),
    ne_of_gt (by linarith : 0 < r + 3)]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_second_moment_pos {r y v : ℝ} (hr : 0 ≤ r) (hy : 0 < y)
    (hv : 0 ≤ v) (hmean : v * (r + 1) < 2) :
    0 < ∫ t in (0 : ℝ)..1, (1 - (1 + v) * t) * (1 - t) * (1 - t + t / y) ^ r := by
  let B (t : ℝ) := 1 - t + t / y
  let W (t : ℝ) := (1 - (1 + v) * t) * (1 - t) * t ^ r
  let h (t : ℝ) := (1 / t - 1 + 1 / y) ^ r
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hvp, (div_le_one hvp).mpr (by linarith)⟩
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < B t := by
    convert direct_base_pos (by norm_num : (0 : ℝ) < 1) hy ht using 1 <;> simp [B]
  have hbase (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < 1 / t - 1 + 1 / y := by
    have hrec : 1 ≤ 1 / t := (one_le_div ht.1).mpr ht.2
    linarith [one_div_pos.mpr hy]
  have hanti : AntitoneOn h (Ioc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply Real.rpow_le_rpow (hbase t ht).le _ hr
    linarith [one_div_le_one_div_of_le hs.1 hst]
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    have hs : 0 ≤ 1 - (1 + v) * t := by
      have hh := (lt_div_iff₀ hvp).mp ht.2
      nlinarith only [hh]
    exact mul_nonneg (mul_nonneg hs (sub_nonneg.mpr (le_trans ht.2.le hc.2))) (Real.rpow_nonneg ht.1.le _)
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    have hs : 1 - (1 + v) * t ≤ 0 := by
      have hh := (div_lt_iff₀ hvp).mp ht.1
      nlinarith only [hh]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr ht.2.le))
      (Real.rpow_nonneg (le_trans hc.1.le ht.1.le) _)
  have hWI : IntervalIntegrable W MeasureTheory.volume 0 1 := by
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (continuous_const.sub continuous_id)).mul
      (continuous_id.rpow_const (fun _ => Or.inr hr))).intervalIntegrable _ _
  have hVI : IntervalIntegrable
      (fun t : ℝ => (1 - (1 + v) * t) * (1 - t) * (B t) ^ r) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (continuous_const.sub continuous_id)).continuousOn.mul
      (((continuous_const.sub continuous_id).add (continuous_id.div_const y)).continuousOn.rpow_const
        (fun t ht => Or.inl (hB t ht).ne'))
  have hEq : EqOn (fun t => W t * h t)
      (fun t => (1 - (1 + v) * t) * (1 - t) * (B t) ^ r) (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only [W, h]
    rw [mul_assoc ((1 - (1 + v) * t) * (1 - t)) (t ^ r),
      ← Real.mul_rpow ht.1.le (hbase t ⟨ht.1, ht.2.le⟩).le]
    have hb : t * (1 / t - 1 + 1 / y) = B t := by
      dsimp only [B]
      field_simp [ht.1.ne', hy.ne']
      <;> ring
    rw [hb]
  have hWhI : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1 :=
    hVI.congr_uIoo (by simpa [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hEq.symm)
  have hi := integral_sign_change_antitone hc hleft hright hanti hWI hWhI
  have hmass : 0 < ∫ t in (0 : ℝ)..1, W t := by
    rw [direct_beta_value hr]
    exact div_pos (sub_pos.mpr hmean) (by positivity)
  have hhc : 0 < h c := Real.rpow_pos_of_pos (hbase c hc) r
  have heqint := intervalIntegral.integral_congr_Ioo_of_le
    (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1) hEq
  rw [heqint] at hi
  simpa only [B] using lt_of_lt_of_le (mul_pos hhc hmass) hi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_deriv_second {p y v : ℝ} (hp : 3 ≤ p) (hy : 0 < y) :
    HasDerivAt (fun u => skewPowerRemainder p v 1 u)
      (((p - 1) * (p - 2) * y ^ (p - 3)) *
        (∫ t in (0 : ℝ)..1,
          (1 - (1 + v) * t) * (1 - t) * (1 - t + t / y) ^ (p - 3))) y := by
  let z : ℝ := 1 - 1 / y
  have hz : z < 1 := by dsimp only [z]; linarith [one_div_pos.mpr hy]
  have hdz : HasDerivAt (fun u : ℝ => 1 - 1 / u) (1 / y ^ 2) y := by
    convert! (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id y) hy.ne') using 1 <;>
      simp only [id_eq] <;> ring
  have hdM := (hasDerivAt_signedChordMoment v (p - 2) 0 hz).comp y hdz
  have hdP := (hasDerivAt_id y).rpow_const (p := p - 2) (Or.inl hy.ne')
  have hD := (hdP.mul hdM).const_mul (p - 1)
  have hEq : (fun u => skewPowerRemainder p v 1 u) =ᶠ[𝓝 y]
      (fun u => (p - 1) * (u ^ (p - 2) * signedChordMoment v (p - 2) 0 (1 - 1 / u))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
    rw [skewPowerRemainder_positive_chord (by linarith) (by norm_num) hu v]
    ring
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t * z := by
    convert direct_base_pos (by norm_num : (0 : ℝ) < 1) hy ht using 1 <;> dsimp [z] <;> ring
  have hI (k : ℕ) (a : ℝ) : IntervalIntegrable
      (fun t : ℝ => (1 - (1 + v) * t) * t ^ k * (1 - t * z) ^ a) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).mul (continuous_id.pow k)).continuousOn).mul
      ((continuous_const.sub (continuous_id.mul continuous_const)).continuousOn.rpow_const
        (fun t ht => Or.inl (hB t ht).ne'))
  have hmoment : signedChordMoment v (p - 2) 0 z - (1 / y) * signedChordMoment v (p - 3) 1 z =
      ∫ t in (0 : ℝ)..1,
        (1 - (1 + v) * t) * (1 - t) * (1 - t + t / y) ^ (p - 3) := by
    unfold signedChordMoment
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hI 0 (p - 2)) ((hI 1 (p - 3)).const_mul (1 / y))]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only
    rw [pow_zero, pow_one, mul_one, show p - 2 = (p - 3) + 1 by ring,
      Real.rpow_add (hB t ht), Real.rpow_one]
    rw [show 1 - t * z = 1 - t + t / y by dsimp [z]; ring]
    ring
  have hpow : y ^ (p - 2) = y ^ (p - 3) * y := by
    rw [show p - 2 = (p - 3) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
  convert! hD.congr_of_eventuallyEq hEq using 1
  rw [← hmoment]
  dsimp only [z]
  simp only [id_eq, Function.comp_apply, Nat.zero_add, one_mul]
  rw [show p - 2 - 1 = p - 3 by ring, hpow]
  norm_num
  field_simp [hy.ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem direct_second_monotone {p v : ℝ} (hp : 3 ≤ p) (hv : 0 ≤ v)
    (hmean : v * (p - 2) < 2) :
    MonotoneOn (fun y => skewPowerRemainder p v 1 y) (Ioi (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · exact ((direct_continuous p v (by linarith)).comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro y hy
    exact (direct_deriv_second hp (by simpa using hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hyP : 0 < y := by simpa using hy
    rw [(direct_deriv_second hp hyP).deriv]
    have hp1 : 0 < p - 1 := by linarith
    have hp2 : 0 < p - 2 := by linarith
    exact mul_nonneg (by positivity)
      (direct_second_moment_pos (by linarith : 0 ≤ p - 3) hyP hv
        (by convert hmean using 1 <;> ring)).le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set Filter
open scoped Topology
private theorem skewPowerRemainder_direct {p v x y Y : ℝ}
    (hp : 3 ≤ p) (hv0 : 0 ≤ v) (hv1 : v < 1) (hmean : v * (p - 2) < 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hY : 0 < Y) (hYy : Y ≤ y) (hy1 : y ≤ 1) :
    min ((p - 1 - v) * Y ^ (p - 2) / p) (skewPowerRemainder p v 1 Y) ≤
      skewPowerRemainder p v x y := by
  have hy : 0 < y := lt_of_lt_of_le hY hYy
  have hz : skewPowerRemainder p v 0 Y ≤ skewPowerRemainder p v 0 y := by
    rw [skewPowerRemainder_zero_left (by linarith) hY.le,
      skewPowerRemainder_zero_left (by linarith) hy.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY.le hYy (by linarith)) (by linarith))
      (by linarith)
  have ho := direct_second_monotone hp hv0 hmean hY hy hYy
  calc
    _ = min (skewPowerRemainder p v 0 Y) (skewPowerRemainder p v 1 Y) := by
      rw [skewPowerRemainder_zero_left (by linarith) hY.le]
    _ ≤ min (skewPowerRemainder p v 0 y) (skewPowerRemainder p v 1 y) := min_le_min hz ho
    _ ≤ _ := direct_first_endpoint_min hp ⟨hx0, hx1⟩ hy hv0
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem normalizedRemainder_antitone {e E x y : ℝ}
    (he : 3 ≤ e) (heE : e ≤ E) (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    powerRemainder E x y / (E - 1) ≤ powerRemainder e x y / (e - 1) := by
  have he2 : 2 < e := by linarith
  have hE2 : 2 < E := by linarith
  have hi (a : ℝ) (ha : 2 < a) :
      IntervalIntegrable (fun t : ℝ => (1 - t) * |y + t * (x - y)| ^ (a - 2))
        MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))
  unfold powerRemainder
  rw [mul_div_cancel_left₀ _ (by linarith : E - 1 ≠ 0),
    mul_div_cancel_left₀ _ (by linarith : e - 1 ≠ 0)]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hi E hE2) (hi e he2)
  intro t ht
  have hbase : 0 < y + t * (x - y) := by
    by_cases ht0 : t = 0
    · simpa only [ht0, zero_mul, add_zero] using hy
    · have htP : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hpos := mul_pos htP hx
      have hn := mul_nonneg (sub_nonneg.mpr ht.2) hy.le
      nlinarith only [hpos, hn]
  have hbase1 : y + t * (x - y) ≤ 1 := by
    have hleft := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy1)
    have hright := mul_nonneg ht.1 (sub_nonneg.mpr hx1)
    nlinarith only [hleft, hright]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  rw [abs_of_pos hbase]
  exact Real.rpow_le_rpow_of_exponent_ge hbase hbase1 (by linarith)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewPowerRemainder_direct_cell {p e E v x y Y : ℝ}
    (he : 3 ≤ e) (hep : e ≤ p) (hpE : p ≤ E)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hmean : v * (p - 2) < 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hY : 0 < Y) (hYy : Y ≤ y) (hy1 : y ≤ 1) :
    min ((p - 1 - v) * Y ^ (p - 2) / p)
      ((p - 1) * (powerRemainder E 1 Y / (E - 1) -
        v * (powerRemainder e Y 1 / (e - 1)))) ≤ skewPowerRemainder p v x y := by
  have hp : 3 ≤ p := le_trans he hep
  have hY1 : Y ≤ 1 := le_trans hYy hy1
  have hf := normalizedRemainder_antitone hp hpE (by norm_num : (0 : ℝ) < 1)
    (le_refl (1 : ℝ)) hY hY1
  have hr := normalizedRemainder_antitone he hep hY hY1
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ))
  have hc : (p - 1) * (powerRemainder E 1 Y / (E - 1) -
      v * (powerRemainder e Y 1 / (e - 1))) ≤ skewPowerRemainder p v 1 Y := by
    calc
      _ ≤ (p - 1) * (powerRemainder p 1 Y / (p - 1) -
          v * (powerRemainder p Y 1 / (p - 1))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hf (mul_le_mul_of_nonneg_left hr hv0))
          (by linarith)
      _ = _ := by
        unfold skewPowerRemainder
        field_simp [show p - 1 ≠ 0 by linarith]
        <;> ring
  exact (min_le_min (le_refl _) hc).trans
    (skewPowerRemainder_direct hp hv0 hv1 hmean hx0 hx1 hY hYy hy1)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
private theorem powerRemainder_eq_fixed {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    powerRemainder p x y = (x^p-y^p-p*y^(p-1)*(x-y))/(p*(x-y)^2) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hg : y^(p-2)*y = y^(p-1) := by
    rw [← Real.rpow_add_one' hy (show p-2+1 ≠ 0 by linarith only [hp])]
    congr 1
    ring
  have hh := abs_rpow_eq_linear_add_powerRemainder hp x y
  rw [abs_of_nonneg hx, abs_of_nonneg hy, hg] at hh
  apply (eq_div_iff (mul_ne_zero hp0.ne' (pow_ne_zero 2 (sub_ne_zero.mpr hxy)))).mpr
  nlinarith only [hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem Hfixed_eq_remainder {e x y : ℝ} (he : 2 < e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    Hfixed e x y = powerRemainder e x y := by
  exact (powerRemainder_eq_fixed he hx hy hxy).symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem directValue_eq_remainders {p v Y e E : ℝ} (he : 2 < e) (hE : 2 < E)
    (hY : 0 < Y) (hY1 : Y < 1) :
    directValue p v Y e E = min ((p-1-v)*Y^(p-2)/p)
      ((p-1)*(powerRemainder E 1 Y/(E-1)-v*powerRemainder e Y 1/(e-1))) := by
  unfold directValue
  rw [Hfixed_eq_remainder hE (by norm_num) hY.le (ne_of_gt hY1),
    Hfixed_eq_remainder he hY.le (by norm_num) (ne_of_lt hY1)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private structure DirectScalarDomains (p v : ℝ) : Prop where
  v_pos : 0 < v
  v_upper : v < 1
  mean : v*(p-2) < 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_input0_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hv : (⟨12,128⟩ : NamedGuard) ∈ guards)
    (hu : (⟨11,140⟩ : NamedGuard) ∈ guards) (hm : (⟨10,149⟩ : NamedGuard) ∈ guards) :
    DirectScalarDomains p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
  have hvv := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨12,128⟩ hv (by decide)
  have huu := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨11,140⟩ hu (by decide)
  have hmm := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨10,149⟩ hm (by decide)
  change 0 < v128 (actualBounds nodes) thetaQ p tau mu at hvv
  change 0 < v140 (actualBounds nodes) thetaQ p tau mu at huu
  change 0 < v149 (actualBounds nodes) thetaQ p tau mu at hmm
  rw [model_128] at hvv
  rw [model_149] at hmm
  have he : v140 (actualBounds nodes) thetaQ p tau mu = 1-((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
    norm_num [v140, v139, v138, v137, model_128, ProjectedCoefficientTemplate.v103,
      EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2]
    <;> ring_nf <;> simp
  rw [he] at huu
  exact ⟨hvv, by linarith only [huu], by linarith only [hmm]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_input1_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hv : (⟨12,380⟩ : NamedGuard) ∈ guards)
    (hu : (⟨11,392⟩ : NamedGuard) ∈ guards) (hm : (⟨10,401⟩ : NamedGuard) ∈ guards) :
    DirectScalarDomains p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar) := by
  have hvv := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨12,380⟩ hv (by decide)
  have huu := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨11,392⟩ hu (by decide)
  have hmm := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨10,401⟩ hm (by decide)
  change 0 < v380 (actualBounds nodes) thetaQ p tau mu at hvv
  change 0 < v392 (actualBounds nodes) thetaQ p tau mu at huu
  change 0 < v401 (actualBounds nodes) thetaQ p tau mu at hmm
  rw [model_380] at hvv
  rw [model_401] at hmm
  have he : v392 (actualBounds nodes) thetaQ p tau mu = 1-((thetaQ : ℝ)*(normalizedModel p tau mu).nStar) := by
    norm_num [v392, v391, v390, v389, model_380, ProjectedCoefficientTemplate.v103,
      EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2]
    <;> ring_nf <;> simp
  rw [he] at huu
  exact ⟨hvv, by linarith only [huu], by linarith only [hmm]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_total_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hv : (⟨12,626⟩ : NamedGuard) ∈ guards)
    (hu : (⟨11,633⟩ : NamedGuard) ∈ guards) (hm : (⟨10,642⟩ : NamedGuard) ∈ guards) :
    DirectScalarDomains p ((thetaQ : ℝ)) := by
  have hvv := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨12,626⟩ hv (by decide)
  have huu := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨11,633⟩ hu (by decide)
  have hmm := direct_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨10,642⟩ hm (by decide)
  change 0 < v626 (actualBounds nodes) thetaQ p tau mu at hvv
  change 0 < v633 (actualBounds nodes) thetaQ p tau mu at huu
  change 0 < v642 (actualBounds nodes) thetaQ p tau mu at hmm
  rw [model_626] at hvv
  rw [model_642] at hmm
  have he : v633 (actualBounds nodes) thetaQ p tau mu = 1-((thetaQ : ℝ)) := by
    norm_num [v633, v632, v631, v630, model_626, ProjectedCoefficientTemplate.v103,
      EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2]
    <;> ring_nf <;> simp
  rw [he] at huu
  exact ⟨hvv, by linarith only [huu], by linarith only [hmm]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private structure BaseDomains (B : Fin 754 → RatBounds) (p tau mu : ℝ) : Prop where
  e_p : lo B 0 ≤ p
  p_E : p ≤ hi B 0
  a_pos : 0 < lo B 11
  u_pos : 0 < lo B 22
  d_pos : 0 < lo B 47
  a_lower : lo B 11 ≤ (normalizedModel p tau mu).a
  u_lower : lo B 22 ≤ (normalizedModel p tau mu).u
  d_lower : lo B 47 ≤ (normalizedModel p tau mu).d
  a_upper : lo B 11 < 1
  u_upper : lo B 22 < 1
  d_upper : lo B 47 < 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_base_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) :
    BaseDomains (actualBounds nodes) p tau mu := by
  let B := actualBounds nodes
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have h11 := contains_at hr 11 (by change 11 < 754; decide)
  have h22 := contains_at hr 22 (by change 22 < 754; decide)
  have h47 := contains_at hr 47 (by change 47 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 11) (EndpointNormalizedModel541.v11 p tau mu) at h11
  change Contains (boundsAt (nodes.take 754) 22) (EndpointNormalizedModel541.v22 p tau mu) at h22
  change Contains (boundsAt (nodes.take 754) 47) (EndpointNormalizedModel541.v47 p tau mu) at h47
  rw [boundsAt_take nodes 754 11 (by decide), ProjectedCoefficientTemplate.base_11] at h11
  rw [boundsAt_take nodes 754 22 (by decide), ProjectedCoefficientTemplate.base_22] at h22
  rw [boundsAt_take nodes 754 47 (by decide), ProjectedCoefficientTemplate.base_47] at h47
  have he := exponent_enclosed thetaQ p tau mu hinputs hcheck hshape
  have ha := checked_guard_lower hcheck ⟨27,11⟩ (hrequired _ (by simp))
  have hu := checked_guard_lower hcheck ⟨34,22⟩ (hrequired _ (by simp))
  have hd := checked_guard_lower hcheck ⟨29,47⟩ (hrequired _ (by simp))
  change 0 < lo B 11 at ha
  change 0 < lo B 22 at hu
  change 0 < lo B 47 at hd
  have hneg : -1/p < 0 := div_neg_of_neg_of_pos (by norm_num) hp
  have ha1 : (normalizedModel p tau mu).a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) hneg
  have hu1 : (normalizedModel p tau mu).u < 1 := by
    change (2+tau^p)^(-1/p) < 1
    have htau : 0 ≤ tau^p := Real.rpow_nonneg ht.1.le _
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [htau] : 1 < 2+tau^p) hneg
  have hup : 0 ≤ (normalizedModel p tau mu).u := by
    change 0 ≤ (2+tau^p)^(-1/p)
    apply Real.rpow_nonneg
    have htau : 0 ≤ tau^p := Real.rpow_nonneg ht.1.le _
    linarith only [htau]
  have hdu : (normalizedModel p tau mu).d ≤ (normalizedModel p tau mu).u := by
    change tau*(normalizedModel p tau mu).u ≤ (normalizedModel p tau mu).u
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le hup
  exact ⟨he.1,he.2,ha,hu,hd,h11.1,h22.1,h47.1,h11.1.trans_lt ha1,
    h22.1.trans_lt hu1,h47.1.trans_lt (hdu.trans_lt hu1)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem direct_lower_coordinate_le_one {p : ℝ} (hp : 0 < p)
    (Z : Fin 3 → ℝ) (hZ : ∀ i, 0 ≤ Z i) (hZp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Z = 1) (i : Fin 3) :
    Z i ≤ 1 := by
  have hh : |Z i| ^ p ≤ _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Z :=
    Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (Z j)) p) (Finset.mem_univ i)
  rw [hZp, abs_of_nonneg (hZ i)] at hh
  have hh' : (Z i) ^ p ≤ (1 : ℝ) ^ p := by simpa only [Real.one_rpow] using hh
  exact (Real.rpow_le_rpow_iff (hZ i) (by norm_num : (0 : ℝ) ≤ 1) hp).mp hh'
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_physical_direct_cell_lower {p e E v n m A theta : ℝ}
    (he : 3 ≤ e) (hep : e ≤ p) (hpE : p ≤ E)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hmean : v * (p - 2) < 2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (X Y Y0 k : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hY0 : ∀ i, 0 < Y0 i) (hY0Y : ∀ i, Y0 i ≤ Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hk : ∀ i, k i ≤ min ((p - 1 - v) * (Y0 i) ^ (p - 2) / p)
      ((p - 1) * (powerRemainder E 1 (Y0 i) / (E - 1) -
        v * (powerRemainder e (Y0 i) 1 / (e - 1))))) :
    ∃ f : ℝ, (∑ i, (A * k i / n) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have hp : 3 ≤ p := le_trans he hep
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hscalar (i : Fin 3) : k i ≤ skewPowerRemainder p v (X i) (Y i) := by
    apply (hk i).trans
    exact skewPowerRemainder_direct_cell he hep hpE hv0 hv1 hmean (hX i)
      (direct_lower_coordinate_le_one hp0 X hX hXp i) (hY0 i) (hY0Y i)
      (direct_lower_coordinate_le_one hp0 Y (fun j => (hY j).le) hYp i)
  have hs : (∑ i, k i * (X i - Y i) ^ 2) ≤
      ∑ i, skewPowerRemainder p v (X i) (Y i) * (X i - Y i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _hi
    exact mul_le_mul_of_nonneg_right (hscalar i) (sq_nonneg _)
  have hcost := sum_skewPowerRemainder_eq_unitDefects hp2 v X Y hXp hYp
  refine ⟨0, ?_⟩
  have heq : (∑ i, (A * k i / n) * (n * (X i - Y i) - 0 * Y i) ^ 2) =
      A * n * (∑ i, k i * (X i - Y i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    field_simp [hn.ne']
    <;> ring
  rw [heq]
  calc
    _ ≤ A * n * (∑ i, skewPowerRemainder p v (X i) (Y i) * (X i - Y i) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hA hn.le)
    _ = A * n * ((1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y)) := by rw [hcost]
    _ = _ := by
      rw [normSupportDefect_of_unit_smul hp2 hn hm X Y hXp hYp,
        normSupportDefect_of_unit_smul hp2 hm hn Y X hYp hXp]
      have hscale := congrArg (fun t : ℝ => A * t * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y)) hratio
      nlinarith only [hscale]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_physical_input0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (i : Fin 3) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, (∑ m, (if m=i then lo B 253 else lo B 373)*
      ((19/50 : ℝ)*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p ((19/50 : ℝ) • X) ((normalizedModel p tau mu).nStar • Y)-
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) ((19/50 : ℝ) • X)) := by
  have ht0 : 0 < tau := ht.1
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := positiveReferenceUnit p tau i
  let Y0 := fun m : Fin 3 => if m=i then lo B 47 else lo B 22
  let v := (thetaQ : ℝ)*cy.nStar/(19/50)
  let k := fun m => directValue p v (Y0 m) (lo B 0) (hi B 0)
  have hb := original_direct_base_domains thetaQ p tau mu hinputs hcheck hshape hbase hp ht
  have hs := original_direct_input0_domains thetaQ p tau mu hinputs hcheck hshape
    (hscalar _ (by simp)) (hscalar _ (by simp)) (hscalar _ (by simp))
  have hy := positiveReferenceUnit_data hp ht.1 ht.2.le i
  have hnstar : 0 < cy.nStar := by
    change 0 < (3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hY0 (m : Fin 3) : 0 < Y0 m := by
    dsimp only [Y0]
    split_ifs
    · exact hb.d_pos
    · exact hb.u_pos
  have hY0Y (m : Fin 3) : Y0 m ≤ Y m := by
    change (if m=i then lo B 47 else lo B 22) ≤
      if m=i then (normalizedModel p tau 0).d else (normalizedModel p tau 0).u
    split_ifs
    · exact hb.d_lower
    · exact hb.u_lower
  have hY01 (m : Fin 3) : Y0 m < 1 := by
    dsimp only [Y0]
    split_ifs
    · exact hb.d_upper
    · exact hb.u_upper
  have hk (m : Fin 3) : k m ≤ min ((p-1-v)*(Y0 m)^(p-2)/p)
      ((p-1)*(powerRemainder (hi B 0) 1 (Y0 m)/(hi B 0-1)-
        v*(powerRemainder (lo B 0) (Y0 m) 1/(lo B 0-1)))) := by
    simpa only [mul_div_assoc] using le_of_eq (directValue_eq_remainders (by linarith only [hfloor])
      (by linarith only [hfloor,hb.e_p,hb.p_E]) (hY0 m) (hY01 m))
  have hratio : v*(19/50 : ℝ) = (thetaQ : ℝ)*cy.nStar := by dsimp only [v]; ring
  obtain ⟨f,hf⟩ := skewSupport_physical_direct_cell_lower hfloor hb.e_p hb.p_E hs.v_pos.le hs.v_upper hs.mean
    (by norm_num : (0 : ℝ) < 19/50) hnstar (by linarith only [hmu] : 0 ≤ 2-mu)
    hratio X Y Y0 k hX hy.1 hY0 hY0Y hXp hy.2.1 hk
  have hc (m : Fin 3) : (if m=i then lo B 253 else lo B 373) ≤ (2-mu)*k m/(19/50) := by
    by_cases hm : m=i
    · have hh := (bound_253 thetaQ p tau mu hinputs hcheck hshape).1
      change lo B 253 ≤ ((2-mu)/(19/50))*directValue p v (lo B 47) (lo B 0) (hi B 0) at hh
      simp only [k, Y0, if_pos hm]
      change lo B 253 ≤ (2-mu)*directValue p v (lo B 47) (lo B 0) (hi B 0)/(19/50)
      nlinarith only [hh]
    · have hh := (bound_373 thetaQ p tau mu hinputs hcheck hshape).1
      change lo B 373 ≤ ((2-mu)/(19/50))*directValue p v (lo B 22) (lo B 0) (hi B 0) at hh
      simp only [k, Y0, if_neg hm]
      change lo B 373 ≤ (2-mu)*directValue p v (lo B 22) (lo B 0) (hi B 0)/(19/50)
      nlinarith only [hh]
  refine ⟨f, le_trans ?_ hf⟩
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hc m) (sq_nonneg _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_physical_input1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (i : Fin 3) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, (∑ m, (if m=i then lo B 505 else lo B 625)*
      ((1 : ℝ)*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p ((1 : ℝ) • X) ((normalizedModel p tau mu).nStar • Y)-
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) ((1 : ℝ) • X)) := by
  have ht0 : 0 < tau := ht.1
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := positiveReferenceUnit p tau i
  let Y0 := fun m : Fin 3 => if m=i then lo B 47 else lo B 22
  let v := (thetaQ : ℝ)*cy.nStar
  let k := fun m => directValue p v (Y0 m) (lo B 0) (hi B 0)
  have hb := original_direct_base_domains thetaQ p tau mu hinputs hcheck hshape hbase hp ht
  have hs := original_direct_input1_domains thetaQ p tau mu hinputs hcheck hshape
    (hscalar _ (by simp)) (hscalar _ (by simp)) (hscalar _ (by simp))
  have hy := positiveReferenceUnit_data hp ht.1 ht.2.le i
  have hnstar : 0 < cy.nStar := by
    change 0 < (3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hY0 (m : Fin 3) : 0 < Y0 m := by
    dsimp only [Y0]
    split_ifs
    · exact hb.d_pos
    · exact hb.u_pos
  have hY0Y (m : Fin 3) : Y0 m ≤ Y m := by
    change (if m=i then lo B 47 else lo B 22) ≤
      if m=i then (normalizedModel p tau 0).d else (normalizedModel p tau 0).u
    split_ifs
    · exact hb.d_lower
    · exact hb.u_lower
  have hY01 (m : Fin 3) : Y0 m < 1 := by
    dsimp only [Y0]
    split_ifs
    · exact hb.d_upper
    · exact hb.u_upper
  have hk (m : Fin 3) : k m ≤ min ((p-1-v)*(Y0 m)^(p-2)/p)
      ((p-1)*(powerRemainder (hi B 0) 1 (Y0 m)/(hi B 0-1)-
        v*(powerRemainder (lo B 0) (Y0 m) 1/(lo B 0-1)))) := by
    simpa only [mul_div_assoc] using le_of_eq (directValue_eq_remainders (by linarith only [hfloor])
      (by linarith only [hfloor,hb.e_p,hb.p_E]) (hY0 m) (hY01 m))
  have hratio : v*(1 : ℝ) = (thetaQ : ℝ)*cy.nStar := by dsimp only [v]; ring
  obtain ⟨f,hf⟩ := skewSupport_physical_direct_cell_lower hfloor hb.e_p hb.p_E hs.v_pos.le hs.v_upper hs.mean
    (by norm_num : (0 : ℝ) < 1) hnstar (by linarith only [hmu] : 0 ≤ 2-mu)
    hratio X Y Y0 k hX hy.1 hY0 hY0Y hXp hy.2.1 hk
  have hc (m : Fin 3) : (if m=i then lo B 505 else lo B 625) ≤ (2-mu)*k m/(1) := by
    by_cases hm : m=i
    · have hh := (bound_505 thetaQ p tau mu hinputs hcheck hshape).1
      change lo B 505 ≤ (2-mu)*directValue p v (lo B 47) (lo B 0) (hi B 0) at hh
      simp only [k, Y0, if_pos hm]
      change lo B 505 ≤ (2-mu)*directValue p v (lo B 47) (lo B 0) (hi B 0)/(1)
      simpa only [div_one] using hh
    · have hh := (bound_625 thetaQ p tau mu hinputs hcheck hshape).1
      change lo B 625 ≤ (2-mu)*directValue p v (lo B 22) (lo B 0) (hi B 0) at hh
      simp only [k, Y0, if_neg hm]
      change lo B 625 ≤ (2-mu)*directValue p v (lo B 22) (lo B 0) (hi B 0)/(1)
      simpa only [div_one] using hh
  refine ⟨f, le_trans ?_ hf⟩
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hc m) (sq_nonneg _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_physical_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) :
    let B := actualBounds nodes
    let Y := fun _m : Fin 3 => (normalizedModel p tau mu).a
    ∃ gamma : ℝ, (∑ m, lo B 746*(X m-Y m-gamma)^2) ≤
      mu*(normSupportDefect p ((1 : ℝ) • X) ((1 : ℝ) • Y)-
        (thetaQ : ℝ)*normSupportDefect p ((1 : ℝ) • Y) ((1 : ℝ) • X)) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := fun _m : Fin 3 => cy.a
  let Y0 := fun _m : Fin 3 => lo B 11
  let k := fun _m : Fin 3 => directValue p (thetaQ : ℝ) (lo B 11) (lo B 0) (hi B 0)
  have hb := original_direct_base_domains thetaQ p tau mu hinputs hcheck hshape hbase hp ht
  have hs := original_direct_total_domains thetaQ p tau mu hinputs hcheck hshape
    (hscalar _ (by simp)) (hscalar _ (by simp)) (hscalar _ (by simp))
  have hy := totalReferenceUnit_data hp
  have hY : ∀ m, 0 < Y m := fun _ => hy.1
  have hY0 : ∀ m, 0 < Y0 m := fun _ => hb.a_pos
  have hY0Y : ∀ m, Y0 m ≤ Y m := fun _ => hb.a_lower
  have hk (m : Fin 3) : k m ≤ min ((p-1-(thetaQ : ℝ))*(Y0 m)^(p-2)/p)
      ((p-1)*(powerRemainder (hi B 0) 1 (Y0 m)/(hi B 0-1)-
        (thetaQ : ℝ)*(powerRemainder (lo B 0) (Y0 m) 1/(lo B 0-1)))) := by
    simpa only [mul_div_assoc] using le_of_eq (directValue_eq_remainders (by linarith only [hfloor])
      (by linarith only [hfloor,hb.e_p,hb.p_E]) hb.a_pos hb.a_upper)
  have hratio : (thetaQ : ℝ)*1 = (thetaQ : ℝ)*1 := rfl
  obtain ⟨f,hf⟩ := skewSupport_physical_direct_cell_lower hfloor hb.e_p hb.p_E hs.v_pos.le hs.v_upper hs.mean
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hmu
    hratio X Y Y0 k hX hY hY0 hY0Y hXp hy.2.2 hk
  have hc : lo B 746 ≤ mu*directValue p (thetaQ : ℝ) (lo B 11) (lo B 0) (hi B 0) :=
    (bound_746 thetaQ p tau mu hinputs hcheck hshape).1
  refine ⟨f*cy.a, le_trans ?_ hf⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun m _ =>
    mul_le_mul_of_nonneg_right hc (sq_nonneg (X m-Y m-f*cy.a)))
  simpa only [Y, k, one_mul, div_one] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_common_positive {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards) :
    0 < directDiagonal (actualBounds nodes) ∧ 0 < directOther (actualBounds nodes) ∧
      0 < directTotal (actualBounds nodes) := by
  have hd := checked_guard_lower hcheck ⟨22,749⟩ (hrequired _ (by simp))
  have ho := checked_guard_lower hcheck ⟨23,752⟩ (hrequired _ (by simp))
  have hw := checked_guard_lower hcheck ⟨24,753⟩ (hrequired _ (by simp))
  change (0 : ℝ) < ((boundsAt nodes 749).lo : ℝ) at hd
  change (0 : ℝ) < ((boundsAt nodes 752).lo : ℝ) at ho
  change (0 : ℝ) < ((boundsAt nodes 753).lo : ℝ) at hw
  exact ⟨hd.trans_le (bound_749 thetaQ p tau mu hinputs hcheck hshape).1,
    ho.trans_le (bound_752 thetaQ p tau mu hinputs hcheck hshape).1,
    hw.trans_le (bound_753 thetaQ p tau mu hinputs hcheck hshape).1⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem direct_coordinate_weaken {n E : ℝ} (c k X Y : Fin 3 → ℝ)
    (hc : ∀ m, c m ≤ k m)
    (hb : ∃ f : ℝ, (∑ m, k m*(n*(X m-Y m)-f*Y m)^2) ≤ E) :
    ∃ f : ℝ, (∑ m, c m*(n*(X m-Y m)-f*Y m)^2) ≤ E := by
  obtain ⟨f,hf⟩ := hb
  exact ⟨f,(Finset.sum_le_sum (fun m _ =>
    mul_le_mul_of_nonneg_right (hc m) (sq_nonneg _))).trans hf⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_uniform_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 2 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (i : Fin 3)
    {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, (∑ m, (if m=i then directDiagonal B else directOther B)*
      (n*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • X) ((normalizedModel p tau mu).nStar • Y)-
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) (n • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  let c := fun m : Fin 3 => if m=i then directDiagonal B else directOther B
  have ht0 : 0 < tau := ht.1
  have hp0 : 0 < p := by linarith only [hp]
  have hpos := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have hc (m : Fin 3) : 0 < c m := by
    dsimp only [c]
    split_ifs
    · exact hpos.1
    · exact hpos.2.1
  have hY := positiveReferenceUnit_data hp0 ht.1 ht.2.le i
  have hmstar : 0 < (normalizedModel p tau mu).nStar := by
    change 0 < (3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hc0 (m : Fin 3) : c m ≤ if m=i then lo B 253 else lo B 373 := by
    dsimp only [c,directDiagonal,directOther]
    split_ifs <;> exact min_le_left _ _
  have hc1 (m : Fin 3) : c m ≤ if m=i then lo B 505 else lo B 625 := by
    dsimp only [c,directDiagonal,directOther]
    split_ifs <;> exact min_le_right _ _
  have hleft := direct_coordinate_weaken c (fun m => if m=i then lo B 253 else lo B 373) X Y hc0
    (original_direct_physical_input0 thetaQ p tau mu hinputs hcheck hshape hbase hscalar0 hfloor
      hp0 ht hmu X hX hXp i)
  have hright := direct_coordinate_weaken c (fun m => if m=i then lo B 505 else lo B 625) X Y hc1
    (original_direct_physical_input1 thetaQ p tau mu hinputs hcheck hshape hbase hscalar1 hfloor
      hp0 ht hmu X hX hXp i)
  exact physical_curvature_length_transfer hp (by norm_num : (0 : ℝ) < 19/50) hn0 hn1
    hmstar c X Y hc hY.1 hXp hY.2.1 hleft hright
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_uniform_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) :
    ∃ gamma : ℝ, directTotal (actualBounds nodes)*(∑ m, (X m-(normalizedModel p tau mu).a-gamma)^2) ≤
      mu*(normSupportDefect p X (fun _m : Fin 3 => (normalizedModel p tau mu).a)-
        (thetaQ : ℝ)*normSupportDefect p (fun _m : Fin 3 => (normalizedModel p tau mu).a) X) := by
  obtain ⟨gamma,hg⟩ := original_direct_physical_total thetaQ p tau mu hinputs hcheck hshape
    hbase hscalar hfloor hp ht hmu X hX hXp
  exact ⟨gamma,by simpa only [directTotal,Finset.mul_sum,one_smul] using hg⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem directFixedZ_positive {B : Fin 754 → RatBounds} {Dq : ℚ}
    (hD : 0 < (Dq : ℝ)) (hcw : 0 < directTotal B) (hM : 0 < directFixedM B Dq) :
    0 < directFixedZ B Dq := by
  unfold directFixedZ
  apply lt_min
  · positivity
  · exact one_div_pos.mpr (add_pos (div_pos (by norm_num) hcw) (div_pos (by norm_num) hM))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_allocation {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hD0 : 1/directDiagonal (actualBounds nodes)+(hi (actualBounds nodes) 1)^2/
      (2*directOther (actualBounds nodes)) ≤ (Dq : ℝ)) (ht0 : 0 < tau) (ht1 : tau ≤ 1) :
    let B := actualBounds nodes
    0 < (Dq : ℝ) ∧ 1/directDiagonal B+tau^2/(2*directOther B) ≤ (Dq : ℝ) ∧
      (1+2*(normalizedModel p tau mu).r)^2/(Dq : ℝ)+directFixedM B Dq ≤ 2*directOther B ∧
      projectionCoefficient (Dq : ℝ) (directFixedM B Dq) (directTotal B) = directFixedZ B Dq := by
  let B := actualBounds nodes
  have hp := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have hDpos : 0 < (Dq : ℝ) :=
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr hp.1)
      (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hp.2.1).le)).trans_le hD0
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have ht := contains_at hr 1 (by change 1 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 1) tau at ht
  rw [boundsAt_take nodes 754 1 (by decide)] at ht
  have hh := contains_at hr 74 (by change 74 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 74) (EndpointNormalizedModel541.v74 p tau mu) at hh
  have hh74 : EndpointNormalizedModel541.v74 p tau mu = (normalizedModel p tau mu).h := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.h (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [boundsAt_take nodes 754 74 (by decide),hh74] at hh
  have ht2 : tau^2 ≤ ((boundsAt nodes 1).hi : ℝ)^2 := pow_le_pow_left₀ ht0.le ht.2 2
  have hh0 : 0 ≤ (normalizedModel p tau mu).h := by
    change 0 ≤ 1+2*((1-tau)/2)
    linarith only [ht1]
  have hh2 : ((normalizedModel p tau mu).h)^2 ≤ ((boundsAt nodes 74).hi : ℝ)^2 :=
    pow_le_pow_left₀ hh0 hh.2 2
  have htdiv := div_le_div_of_nonneg_right ht2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.2.1.le)
  have hhdiv := div_le_div_of_nonneg_right hh2 hDpos.le
  have halloc := add_le_add (le_refl (1/directDiagonal B)) htdiv
  refine ⟨hDpos,halloc.trans hD0,?_,rfl⟩
  change (normalizedModel p tau mu).h^2/(Dq : ℝ)+
    (2*directOther B-(hi B 74)^2/(Dq : ℝ)) ≤ 2*directOther B
  change (normalizedModel p tau mu).h^2/(Dq : ℝ) ≤ (hi B 74)^2/(Dq : ℝ) at hhdiv
  linarith only [hhdiv]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_signed_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 2 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : mu ≤ 1)
    (U : Fin 3 → ℝ) (i : Fin 3) (hdiag : U i ≤ 0) (hother : ∀ m, m ≠ i → 0 ≤ U m)
    (hUp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1) {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau mu
    let Y := projectionStar cy.u cy.d i
    ∃ f : ℝ, (∑ m, (if m=i then directDiagonal B else directOther B)*
      (n*(U m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • U) (cy.nStar • Y)-
        (thetaQ : ℝ)*normSupportDefect p (cy.nStar • Y) (n • U)) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := projectionStar cy.u cy.d i
  let V := reflectCoordinate i U
  have hV (m : Fin 3) : 0 ≤ V m := by
    by_cases hm : m=i
    · subst m
      simpa [V, reflectCoordinate] using neg_nonneg.mpr hdiag
    · simpa [V, reflectCoordinate, hm] using hother m hm
  have hVp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p V = 1 := by rw [reflectCoordinate_powerSum]; exact hUp
  have hYe : positiveReferenceUnit p tau i = reflectCoordinate i Y := by
    ext m
    by_cases hm : m=i <;>
      simp [positiveReferenceUnit, reflectCoordinate, Y, cy, projectionStar, normalizedModel, hm]
  obtain ⟨f,hf⟩ := original_direct_uniform_input thetaQ p tau mu hinputs hcheck hshape
    hbase hscalar0 hscalar1 hcommon hfloor hp ht hmu V hV hVp i hn0 hn1
  rw [hYe] at hf
  have hforward : normSupportDefect p (n • V) (cy.nStar • reflectCoordinate i Y) =
      normSupportDefect p (n • U) (cy.nStar • Y) := by
    simpa only [reflectCoordinate_smul] using reflectCoordinate_support p i (n • U) (cy.nStar • Y)
  have hreverse : normSupportDefect p (cy.nStar • reflectCoordinate i Y) (n • V) =
      normSupportDefect p (cy.nStar • Y) (n • U) := by
    simpa only [reflectCoordinate_smul] using reflectCoordinate_support p i (cy.nStar • Y) (n • U)
  rw [hforward, hreverse] at hf
  have herr (m : Fin 3) : (n*(V m-reflectCoordinate i Y m)-f*reflectCoordinate i Y m)^2 =
      (n*(U m-Y m)-f*Y m)^2 := by
    by_cases hm : m=i
    · simp only [V, reflectCoordinate, if_pos hm]
      ring
    · simp only [V, reflectCoordinate, if_neg hm]
  simp_rw [herr] at hf
  exact ⟨f, hf⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem direct_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun m => v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_direct_input_energy {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hscalar2 : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hD0 : 1/directDiagonal (actualBounds nodes)+(hi (actualBounds nodes) 1)^2/
      (2*directOther (actualBounds nodes)) ≤ (Dq : ℝ))
    (hM : 0 < directFixedM (actualBounds nodes) Dq)
    (hp : 2 < p) (ht : tau ∈ Ioo (1/2 : ℝ) 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau mu
    let Y := cyclicReference p tau
    directFixedZ B Dq*(∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2+
      (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤
      (2-mu)*(∑ i, (normSupportDefect p (X.inputs i) (Y i)-
        (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i)))+
      mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y)-
        (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs)) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := cyclicReference p tau
  let n := fun i => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)
  let inputEnergy := fun i => (2-mu)*(normSupportDefect p (X.inputs i) (Y i) -
    (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))
  let totalEnergy := mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
    (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs))
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht01 : tau ∈ Ioo (0 : ℝ) 1 := ⟨ht0,ht.2⟩
  have ht2 : tau < 2 := by linarith only [ht.2]
  have hrow (i : Fin 3) : ∃ f : ℝ,
      let e := fun m => projectionInputError X.inputs n cy.u cy.d i m - f*projectionStar cy.u cy.d i m
      directDiagonal B*(e i)^2 + directOther B*((e (projectionNext i))^2+(e (projectionPrev i))^2) ≤
        inputEnergy i := by
    let U := fun m => X.inputs i m/n i
    have hUp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1 := direct_normalized_unit hp0 _ (X.input_pos i)
    have hUd : U i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) (X.input_pos i).le
    have hUo (m : Fin 3) (hm : m ≠ i) : 0 ≤ U m :=
      div_nonneg (hother i m hm) (X.input_pos i).le
    obtain ⟨f,hf⟩ := original_direct_signed_input thetaQ p tau mu hinputs hcheck hshape
      hbase hscalar0 hscalar1 hcommon hfloor hp ht01 hmu1 U i hUd hUo hUp
      (hN i) (X.input_le_one i)
    have hrepr : n i • U = X.inputs i := by
      ext m
      change n i*(X.inputs i m/n i) = X.inputs i m
      have hn : n i ≠ 0 := (X.input_pos i).ne'
      field_simp [hn]
    rw [hrepr, normalized_reference_rows (p := p) (mu := mu) ht0 ht2 i] at hf
    have herr (m : Fin 3) : n i*(U m-projectionStar cy.u cy.d i m)-f*projectionStar cy.u cy.d i m =
        projectionInputError X.inputs n cy.u cy.d i m-f*projectionStar cy.u cy.d i m := by
      have hx := congrFun hrepr m
      change n i*U m = X.inputs i m at hx
      dsimp only [projectionInputError]
      nlinarith only [hx]
    change (∑ m, (if m=i then directDiagonal B else directOther B)*
      (n i*(U m-projectionStar cy.u cy.d i m)-f*projectionStar cy.u cy.d i m)^2) ≤ inputEnergy i at hf
    simp_rw [herr] at hf
    rw [ProjectedCoefficientTemplate.cyclic_coordinate_quadratic] at hf
    exact ⟨f, hf⟩
  have hWp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (stationarityTotal X.inputs) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal X.inputs)
    rw [X.total_one, Real.one_rpow] at hh
    simpa only [_root_.HlawkaSchatten.DiagonalConstruction.powerSum, Real.norm_eq_abs] using hh.symm
  have htotal := original_direct_uniform_total thetaQ p tau mu hinputs hcheck hshape
    hbase hscalar2 hfloor hp0 ht01 hmu0 (stationarityTotal X.inputs) hW hWp
  have href := normalized_reference_total (mu := mu) hp ht
  rw [← href] at htotal
  have htotal' : ∃ gamma : ℝ,
      directTotal B*(∑ m, (projectionTotalError X.inputs cy.a m-gamma)^2) ≤ totalEnergy := htotal
  have ha := original_direct_allocation thetaQ Dq p tau mu hinputs hcheck hshape hcommon hD0 ht0 ht.2.le
  have hpos := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have htau : tau+2*cy.r = 1 := by change tau+2*((1-tau)/2)=1; ring
  have he := projected_physical_energy X.inputs n inputEnergy (a := cy.a) rfl htau
    hpos.1 hpos.2.1 ha.1 hM hpos.2.2 ha.2.1 ha.2.2.1 hrow htotal'
  change projectionCoefficient (Dq : ℝ) (directFixedM B Dq) (directTotal B)*
    (∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2 +
      (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤ (∑ i, inputEnergy i)+totalEnergy at he
  rw [ha.2.2.2] at he
  simpa only [inputEnergy, totalEnergy, ← Finset.mul_sum] using he
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
private theorem cyclic_unit_pair_product {p tau V K : ℝ}
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ (17/4 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hVlow : (17/25 : ℝ) ≤ V) (hVupper : V ≤ (7/10 : ℝ))
    (hsmallDomain : (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10))
    (hsmallPay : smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤ K)
    (hlargePay : max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ)^(1/p)) (3/10)) (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ)^(1/p)) V)/(normalizedModel p tau 0).PStar ≤ K)
    (hR : 0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
    (hd : 0 < largePairD p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10))
    (hG : 2*(normalizedModel p tau 0).r^(p-1) ≤
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1))
    (hL : largePairL p (normalizedModel p tau 0).r
      ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (n : ℝ) (hn : 0 < n) (v : Fin 3 → ℝ) (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0)
    (hTV : pairOffNorm p v ≤ V) :
    let cy := normalizedModel p tau 0
    normSupportDefect p (n • v) (cy.PStar • largePairReference cy.r cy.C)^2 ≤
      K*normSupportDefect p (cy.PStar • largePairReference cy.r cy.C) (n • v)*
        ((n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2) := by
  let cy := normalizedModel p tau 0
  have hp2 : 2 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hr : 0 < cy.r := by change 0 < (1-tau)/2; linarith only [ht.2]
  have hrU : cy.r < (3/20 : ℝ) := by change (1-tau)/2 < 3/20; linarith only [ht.1]
  have hC : 0 < cy.C := by
    change 0 < (1+2*cy.r^p)^(-1/p)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hm : 0 < cy.PStar := by
    rw [normalized_reference_pair_length hp2 htHalf]
    exact (cyclicReference_norms hp2 htHalf).2.2.1
  have hpay := And.intro hsmallPay hlargePay
  have hvnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v = 1 := by change _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v^(1/p)=1; rw [hv, Real.one_rpow]
  have hrnorm := largePairReference_norm hp0 hr.le (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl)
  have hnV : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (n • v) := by rw [lpNorm_smul hp0, hvnorm, abs_of_pos hn, mul_one]; exact hn
  have hmY : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cy.PStar • largePairReference cy.r cy.C) := by
    rw [lpNorm_smul hp0, hrnorm, abs_of_pos hm, mul_one]
    exact hm
  have hreverse := normSupportDefect_nonneg hp2 (cy.PStar • largePairReference cy.r cy.C) (n • v) hmY hnV
  have hZ : 0 ≤ (n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hT : pairOffNorm p v ≤ (3/10 : ℝ)
  · have hs := normSupportDefect_unit_small_pair_sq_le hp2 hpU
      (by norm_num : (0 : ℝ) < 3/10) (by norm_num : (3/10 : ℝ) < 1) hr.le hC hn hm v hv hb hT hsmallDomain
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.1 hreverse) hZ)
  · have hTQ : (3/10 : ℝ) ≤ pairOffNorm p v := (lt_of_not_ge hT).le
    have hs := normSupportDefect_unit_large_pair_sq_le hp hpU hr hrU
      (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl) hVlow
      hVupper hR hd hG hL v hv hb hTQ hTV hn hm
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.2 hreverse) hZ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
private theorem cyclic_actual_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun m => v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
private theorem actual_cyclic_pair_product {p tau V K : ℝ}
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ (17/4 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hVlow : (17/25 : ℝ) ≤ V) (hVupper : V ≤ (7/10 : ℝ))
    (hsmallDomain : (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10))
    (hsmallPay : smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤ K)
    (hlargePay : max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ)^(1/p)) (3/10)) (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ)^(1/p)) V)/(normalizedModel p tau 0).PStar ≤ K)
    (hR : 0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
    (hd : 0 < largePairD p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10))
    (hG : 2*(normalizedModel p tau 0).r^(p-1) ≤
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1))
    (hL : largePairL p (normalizedModel p tau 0).r
      ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (X : SharpTriple p) (i : Fin 3) (hhead : 0 < stationarityPair X.inputs i i)
    (hTV : pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ V) :
    let cy := normalizedModel p tau 0
    let Y := cyclicReference p tau
    normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i)^2 ≤
      K*normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i)*
        ((projectionPairError X.inputs cy.r i (projectionNext i))^2+
          (projectionPairError X.inputs cy.r i (projectionPrev i))^2) := by
  let cy := normalizedModel p tau 0
  let Y := cyclicReference p tau
  let q := stationarityPair X.inputs i
  let P := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p q
  let U := fun m => q m/P
  let v := cyclicCoordinates i U
  have hp0 : 0 < p := by linarith only [hp]
  have hP : 0 < P := X.pair_pos i
  have hU : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1 := cyclic_actual_normalized_unit hp0 q hP
  have hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1 := (cyclicCoordinates_powerSum p i U).trans hU
  have hb : 0 < v 0 := by change 0 < q i/P; exact div_pos hhead hP
  have hact : P • v = cyclicCoordinates i q := by
    change P • cyclicCoordinates i U = cyclicCoordinates i q
    rw [← cyclicCoordinates_smul]
    congr 1
    ext m
    change P*(q m/P) = q m
    field_simp [hP.ne']
  have href : cy.PStar • largePairReference cy.r cy.C = cyclicCoordinates i (stationarityPair Y i) := by
    rw [normalized_reference_pair_rows (p := p) (by linarith only [ht.1]) ht.2 i,
      cyclicCoordinates_smul, normalized_pair_cyclic_coordinates]
  have h0 : P*v 0 = q i := congrFun hact 0
  have h1 : P*v 1 = q (projectionNext i) := congrFun hact 1
  have h2 : P*v 2 = q (projectionPrev i) := congrFun hact 2
  have he1 : P*(v 1-cy.r*v 0) = projectionPairError X.inputs cy.r i (projectionNext i) := by
    calc
      _ = P*v 1-cy.r*(P*v 0) := by ring
      _ = q (projectionNext i)-cy.r*q i := by rw [h1,h0]
      _ = _ := rfl
  have he2 : P*(v 2-cy.r*v 0) = projectionPairError X.inputs cy.r i (projectionPrev i) := by
    calc
      _ = P*v 2-cy.r*(P*v 0) := by ring
      _ = q (projectionPrev i)-cy.r*q i := by rw [h2,h0]
      _ = _ := rfl
  have hs := cyclic_unit_pair_product hp hpU ht hVlow hVupper hsmallDomain hsmallPay hlargePay
    hR hd hG hL P hP v hv hb hTV
  change normSupportDefect p (P • v) (cy.PStar • largePairReference cy.r cy.C)^2 ≤
    K*
      normSupportDefect p (cy.PStar • largePairReference cy.r cy.C) (P • v)*
        ((P*(v 1-cy.r*v 0))^2+(P*(v 2-cy.r*v 0))^2) at hs
  simpa only [hact, href, cyclicCoordinates_support, he1, he2] using hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
theorem _root_.solution {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu V : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hscalar2 : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hD0 : 1/directDiagonal (actualBounds nodes)+(hi (actualBounds nodes) 1)^2/
      (2*directOther (actualBounds nodes)) ≤ (Dq : ℝ))
    (hM : 0 < directFixedM (actualBounds nodes) Dq)
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ (17/4 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (hVlow : (17/25 : ℝ) ≤ V) (hVupper : V ≤ (7/10 : ℝ))
    (hsmallDomain : (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10))
    (hsmallPay : smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤ 4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq)
    (hlargePay : max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ)^(1/p)) (3/10)) (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ)^(1/p)) V)/(normalizedModel p tau 0).PStar ≤
          4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq)
    (hR : 0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
    (hd : 0 < largePairD p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10))
    (hG : 2*(normalizedModel p tau 0).r^(p-1) ≤
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1))
    (hL : largePairL p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ V) :
    0 ≤ comparisonForwardCost p mu X (cyclicReference p tau)-
      (thetaQ : ℝ)*comparisonReverseCost p mu X (cyclicReference p tau) := by
  let cy := normalizedModel p tau 0
  let Y := cyclicReference p tau
  let A := fun i => normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i)
  let B := fun i => normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i)
  let Z := fun i => (projectionPairError X.inputs cy.r i (projectionNext i))^2+
    (projectionPairError X.inputs cy.r i (projectionPrev i))^2
  let E := (2-mu)*(∑ i, (normSupportDefect p (X.inputs i) (Y i) -
    (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))) +
    mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
      (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs))
  let K := 4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq
  have hp2 : 2 < p := by linarith only [hp]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hreference := cyclicReference_norms hp2 htHalf
  have hB (i : Fin 3) : 0 ≤ B i := by
    have hy : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y i) := by
      rw [hreference.2.2.2.2.2.2 i]
      exact hreference.2.2.1
    exact normSupportDefect_nonneg hp2 _ _ hy (X.pair_pos i)
  have hZ (i : Fin 3) : 0 ≤ Z i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpos := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have ha := original_direct_allocation thetaQ Dq p tau mu hinputs hcheck hshape hcommon hD0
    (by linarith only [ht.1]) ht.2.le
  have hZ0 : 0 < directFixedZ (actualBounds nodes) Dq := directFixedZ_positive ha.1 hpos.2.2 hM
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hproduct (i : Fin 3) : (A i)^2 ≤ K*B i*Z i :=
    actual_cyclic_pair_product hp hpU ht hVlow hVupper hsmallDomain hsmallPay hlargePay
      hR hd hG hL X i (hhead i) (hTV i)
  have henergy : directFixedZ (actualBounds nodes) Dq*(∑ i, Z i) ≤ E :=
    original_direct_input_energy thetaQ Dq p tau mu hinputs hcheck hshape hbase
      hscalar0 hscalar1 hscalar2 hcommon hfloor hD0 hM hp2 htHalf hmu0 hmu1 X hN hdiag hother hW
  have hc := comparison_energy_coupling A B Z hB hZ hK htheta hproduct (le_refl K) henergy
  have he : comparisonForwardCost p mu X Y - (thetaQ : ℝ)*comparisonReverseCost p mu X Y =
      E-(∑ i, (A i-(thetaQ : ℝ)*B i)) := by
    unfold comparisonForwardCost comparisonReverseCost
    dsimp only [E, A, B]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  exact hc
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
