-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.original_projected_cost_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:56:03.538233+00:00
-- url     : https://prove2.me/submissions/10989ded-077f-4199-a0f4-b373413b3bfe

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments
import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_53.hex_21.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_GraphWitnessErasure
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_8e.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientFrameV2
import Definitions.hex_ff.hex_86.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientMathematics
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Definitions.hex_6d.hex_cf.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointFrame
import Definitions.hex_4c.hex_28.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointMathematicsV3
import Definitions.hex_04.hex_43.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointPaymentsV2
import Definitions.hex_29.hex_06.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointTemplate
import Definitions.hex_41.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceEncodingEquality
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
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
import Theorems.hex_00.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_continuous_powerRemainder
import Theorems.hex_a7.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedChordMoment
import Theorems.hex_da.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_antitone
import Theorems.hex_65.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerRemainder_nonneg
import Theorems.hex_3f.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerRemainder_self
import Theorems.hex_1b.hex_dc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_signedChordMoment_quadratic_lower
import Theorems.hex_d8.hex_4a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_signedChordMoment_zero
import Theorems.hex_0b.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_checked_guard_lower
import Theorems.hex_f9.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_graphCheck_sound
import Theorems.hex_aa.hex_5a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_all_endpoint_guards_sound
import Theorems.hex_77.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_normalized_model
import Theorems.hex_25.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_GraphWitnessErasure_templateCheck_sound
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
import Theorems.hex_83.hex_86.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_102
import Theorems.hex_71.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_11
import Theorems.hex_f3.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_22
import Theorems.hex_3a.hex_9e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_47
import Theorems.hex_7c.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_56
import Theorems.hex_48.hex_dd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_boundsAt_take
import Theorems.hex_15.hex_50.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_cyclic_coordinate_quadratic
import Theorems.hex_aa.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half0_model
import Theorems.hex_fc.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half1_model
import Theorems.hex_9a.hex_ae.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half2_model
import Theorems.hex_ac.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_model_498
import Theorems.hex_a5.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_model_501
import Theorems.hex_0c.hex_05.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_model_502
import Theorems.hex_8c.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_projected_guard_value
import Theorems.hex_65.hex_3d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_projected_values_enclosed
import Theorems.hex_f2.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_32
import Theorems.hex_de.hex_44.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_46
import Theorems.hex_49.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_endpointR_eq_largePairR
import Theorems.hex_58.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_endpointValue_eq_largePairK1
import Theorems.hex_21.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_eval_skeleton
import Theorems.hex_ae.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_eq_true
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

private theorem port_index_47 (h : 47 < 503) :
    (⟨47, h⟩ : Fin 503) = (47 : Fin 503) := rfl

private theorem port_index_134 (h : 134 < 503) :
    (⟨134, h⟩ : Fin 503) = (134 : Fin 503) := rfl

private theorem port_index_157 (h : 157 < 503) :
    (⟨157, h⟩ : Fin 503) = (157 : Fin 503) := rfl

private theorem port_index_183 (h : 183 < 503) :
    (⟨183, h⟩ : Fin 503) = (183 : Fin 503) := rfl

private theorem port_index_193 (h : 193 < 503) :
    (⟨193, h⟩ : Fin 503) = (193 : Fin 503) := rfl

private theorem port_index_219 (h : 219 < 503) :
    (⟨219, h⟩ : Fin 503) = (219 : Fin 503) := rfl

private theorem port_index_255 (h : 255 < 503) :
    (⟨255, h⟩ : Fin 503) = (255 : Fin 503) := rfl

private theorem port_index_278 (h : 278 < 503) :
    (⟨278, h⟩ : Fin 503) = (278 : Fin 503) := rfl

private theorem port_index_326 (h : 326 < 503) :
    (⟨326, h⟩ : Fin 503) = (326 : Fin 503) := rfl

private theorem port_index_334 (h : 334 < 503) :
    (⟨334, h⟩ : Fin 503) = (334 : Fin 503) := rfl

private theorem port_index_354 (h : 354 < 503) :
    (⟨354, h⟩ : Fin 503) = (354 : Fin 503) := rfl

private theorem port_index_380 (h : 380 < 503) :
    (⟨380, h⟩ : Fin 503) = (380 : Fin 503) := rfl

private theorem port_index_403 (h : 403 < 503) :
    (⟨403, h⟩ : Fin 503) = (403 : Fin 503) := rfl

private theorem port_index_451 (h : 451 < 503) :
    (⟨451, h⟩ : Fin 503) = (451 : Fin 503) := rfl

private theorem port_index_459 (h : 459 < 503) :
    (⟨459, h⟩ : Fin 503) = (459 : Fin 503) := rfl

private theorem port_index_479 (h : 479 < 503) :
    (⟨479, h⟩ : Fin 503) = (479 : Fin 503) := rfl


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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex RationalInterval
private theorem checkFrom_node {I B : List RatBounds} {nodes : List Node} {j : ℕ} {node : Node}
    (hcheck : checkFrom I B nodes = true) (hget : nodes[j]? = some node) :
    nodeCheck I (B ++ (nodes.take j).map Node.bounds) node = true := by
  induction nodes generalizing B j with
  | nil => simp at hget
  | cons n ns ih =>
      obtain ⟨hn, hns⟩ := Bool.and_eq_true_iff.mp hcheck
      cases j with
      | zero =>
          have he : n = node := by simpa using hget
          subst node
          simpa using hn
      | succ j =>
          have hget' : ns[j]? = some node := by simpa using hget
          have hh := ih hns hget'
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex RationalInterval
/-- No extra discriminant test: nonnegativity and the lower square already occur in the checked fence. -/
private theorem checked_root_lower_square {I : List RatBounds} {nodes : List Node}
    {guards : List NamedGuard} {j i : ℕ} {node : Node} {D : ℝ}
    (hcheck : graphCheck I nodes guards = true) (hget : nodes[j]? = some node)
    (hop : node.operation = .rootHalf i)
    (hdisc : Contains (((nodes.take j).map Node.bounds).getD i ⟨0,0⟩) D) :
    0 ≤ (node.bounds.lo : ℝ) ∧ (node.bounds.lo : ℝ) ^ 2 ≤ D := by
  have hc := checkFrom_node
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcheck).1).2 hget
  have hp := Bool.and_eq_true_iff.mp hc |>.2
  simp only [List.nil_append, hop] at hp
  cases hread : ((nodes.take j).map Node.bounds)[i]? with
  | none =>
      have hr : (List.take j (nodes.map Node.bounds))[i]? = none := by simpa only [List.map_take] using hread
      simp [primitiveBounds, hr] at hp
  | some b =>
      by_cases hf : RationalPower.rootFence b 1 2 node.bounds.lo node.bounds.hi = true
      · have hr := (RationalPower.rootFence_eq_true b 1 2 node.bounds.lo node.bounds.hi).mp hf
        have hL : (0 : ℚ) ≤ node.bounds.lo := hr.2.2.2.1
        have hsq : node.bounds.lo ^ 2 ≤ b.lo := by simpa only [pow_one] using hr.2.2.2.2.2.1
        have hLr : (0 : ℝ) ≤ (node.bounds.lo : ℝ) := Rat.cast_nonneg.mpr hL
        have hsqr : (node.bounds.lo : ℝ) ^ 2 ≤ (b.lo : ℝ) := by exact_mod_cast hsq
        rw [List.getD_eq_getElem?_getD, hread, Option.getD_some] at hdisc
        exact ⟨hLr, hsqr.trans hdisc.1⟩
      · have hf' : RationalPower.rootFence b 1 2 node.bounds.lo node.bounds.hi = false :=
          Bool.eq_false_iff.mpr hf
        have hr : (List.take j (nodes.map Node.bounds))[i]? = some b := by simpa only [List.map_take] using hread
        simp [primitiveBounds, hr, hf'] at hp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private def hi (B : Fin 503 → RatBounds) (i : Fin 503) : ℝ := (B i).hi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private noncomputable def selected0 (B : Fin 503 → RatBounds) : ℝ :=
  max (lo B 157 - hi B 183 * (1 / lo B 47 - 1)) ((lo B 157 + lo B 219) / 2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private noncomputable def selected1 (B : Fin 503 → RatBounds) : ℝ :=
  max (lo B 278 - hi B 326) ((lo B 278 + lo B 354) / 2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private noncomputable def selected2 (B : Fin 503 → RatBounds) : ℝ :=
  max (lo B 403 - hi B 451) ((lo B 403 + lo B 479) / 2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_128 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v128 B thetaQ p tau mu = ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50)) := by
  norm_num [v128, v127, v126, v125, v124, v123, v122, v104, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_134 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v134 B thetaQ p tau mu = (normalizedModel p tau mu).d ^ p := by
  norm_num [v134, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_157 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v157 B thetaQ p tau mu = (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50)))/2 := by
  norm_num [v157, v156, v155, v154, v153, v152, v151, v150, v149, v148, v147, v146, v145, v144, v143, v128, v127, v126, v125, v124, v123, v122, v104, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_183 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v183 B thetaQ p tau mu = (p-1)*(p-2)*(2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50))-1)/6 := by
  norm_num [v183, v182, v181, v180, v179, v178, v177, v176, v175, v174, v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, v162, v161, v128, v127, v126, v125, v124, v123, v122, v104, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_193 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v193 B thetaQ p tau mu = (p-1)/2 := by
  norm_num [v193, v192, v191, v190, v189, v188, v187, v186, v185, v184, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_217 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v217 B thetaQ p tau mu = (lo B 157)^2 - (hi B 183)^2 / (lo B 134 * (lo B 193)^2) := by
  norm_num [v217, v216, v215, v214, v213, v212, v211, v210, v209, v208, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_235 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v235 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).d^(p-2) := by
  norm_num [v235, v234, v233, v232, v231, v230, v229, v228, v225, v224, v223, v222, v221, v220, v202, v201, v200, v199, v198, v197, v196, v195, v194, v133, v132, v131, v130, v129, v104, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_242 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v242 B thetaQ p tau mu = ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).u^(p-2) := by
  norm_num [v242, v241, v240, v239, v238, v237, v236, v228, v225, v224, v223, v222, v221, v220, v202, v201, v200, v199, v198, v197, v196, v195, v194, v133, v132, v131, v130, v129, v104, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_249 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v249 B thetaQ p tau mu = ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar) := by
  norm_num [v249, v248, v247, v246, v245, v244, v243, v121, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_255 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v255 B thetaQ p tau mu = (normalizedModel p tau mu).d^p := by
  norm_num [v255, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_278 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v278 B thetaQ p tau mu = (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/2 := by
  norm_num [v278, v277, v276, v275, v274, v273, v272, v271, v270, v269, v268, v267, v266, v265, v264, v249, v248, v247, v246, v245, v244, v243, v121, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_326 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v326 B thetaQ p tau mu = (p-1)*(p-2)*((1-2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/6+(3-p)*max (1-3*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar)) 0/24) := by
  norm_num [v326, v325, v324, v323, v322, v321, v320, v319, v318, v317, v316, v315, v314, v313, v312, v311, v310, v309, v308, v307, v306, v305, v304, v303, v302, v301, v300, v299, v298, v297, v296, v295, v294, v293, v292, v291, v290, v289, v288, v287, v286, v285, v284, v283, v282, v249, v248, v247, v246, v245, v244, v243, v121, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_334 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v334 B thetaQ p tau mu = (p-1)/p := by
  norm_num [v334, v333, v332, v331, v330, v329, v328, v327, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_352 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v352 B thetaQ p tau mu = (lo B 278)^2 - (hi B 326)^2 / (lo B 255 * (lo B 334)^2) := by
  norm_num [v352, v351, v350, v349, v348, v347, v346, v345, v344, v343, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_370 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v370 B thetaQ p tau mu = (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).d^(p-2) := by
  norm_num [v370, v369, v368, v367, v366, v365, v364, v363, v360, v359, v358, v357, v356, v355, v337, v336, v335, v254, v253, v252, v251, v250, v121, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_377 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v377 B thetaQ p tau mu = (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).u^(p-2) := by
  norm_num [v377, v376, v375, v374, v373, v372, v371, v363, v360, v359, v358, v357, v356, v355, v337, v336, v335, v254, v253, v252, v251, v250, v121, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_403 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v403 B thetaQ p tau mu = (p-1)*(1-(thetaQ : ℝ))/2 := by
  norm_num [v403, v402, v401, v400, v399, v398, v397, v396, v395, v394, v393, v392, v391, v390, v389, v378, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_451 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v451 B thetaQ p tau mu = (p-1)*(p-2)*((1-2*(thetaQ : ℝ))/6+(3-p)*max (1-3*(thetaQ : ℝ)) 0/24) := by
  norm_num [v451, v450, v449, v448, v447, v446, v445, v444, v443, v442, v441, v440, v439, v438, v437, v436, v435, v434, v433, v432, v431, v430, v429, v428, v427, v426, v425, v424, v423, v422, v421, v420, v419, v418, v417, v416, v415, v414, v413, v412, v411, v410, v409, v408, v407, v378, v103, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_459 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v459 B thetaQ p tau mu = (p-1)/p := by
  norm_num [v459, v458, v457, v456, v455, v454, v453, v452, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_477 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v477 B thetaQ p tau mu = (lo B 403)^2 - (hi B 451)^2 / (lo B 380 * (lo B 459)^2) := by
  norm_num [v477, v476, v475, v474, v473, v472, v471, v470, v469, v468, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_495 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v495 B thetaQ p tau mu = mu * selected2 B * (normalizedModel p tau mu).a^(p-2) := by
  norm_num [v495, v494, v493, v492, v491, v490, v489, v488, v485, v484, v483, v482, v481, v480, v462, v461, v460, lo, hi, selected0, selected1, selected2,
    EndpointNormalizedModel541.v0, EndpointNormalizedModel541.v1, EndpointNormalizedModel541.v2,
    base_11, base_22, base_47, base_56, base_102, div_eq_mul_inv, sub_eq_add_neg] <;> (try simp only [port_index_47, port_index_134, port_index_157, port_index_183, port_index_193, port_index_219, port_index_255, port_index_278, port_index_326, port_index_334, port_index_354, port_index_380, port_index_403, port_index_451, port_index_459, port_index_479]) <;> (try ring_nf) <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_128 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 128) (let B := actualBounds nodes; ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50))) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 128 (by change 128 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 128) (v128 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_128] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_134 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 134) (let B := actualBounds nodes; (normalizedModel p tau mu).d ^ p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 134 (by change 134 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 134) (v134 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_134] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_157 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 157) (let B := actualBounds nodes; (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50)))/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 157 (by change 157 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 157) (v157 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_157] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_183 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 183) (let B := actualBounds nodes; (p-1)*(p-2)*(2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar / (19/50))-1)/6) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 183 (by change 183 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 183) (v183 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_183] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_193 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 193) (let B := actualBounds nodes; (p-1)/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 193 (by change 193 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 193) (v193 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_193] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_235 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 235) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).d^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 235 (by change 235 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 235) (v235 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_235] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_242 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 242) (let B := actualBounds nodes; ((normalizedModel p tau mu).A/(19/50)) * selected0 B * (normalizedModel p tau mu).u^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 242 (by change 242 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 242) (v242 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_242] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_249 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 249) (let B := actualBounds nodes; ((thetaQ : ℝ) * (normalizedModel p tau mu).nStar)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 249 (by change 249 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 249) (v249 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_249] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_255 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 255) (let B := actualBounds nodes; (normalizedModel p tau mu).d^p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 255 (by change 255 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 255) (v255 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_255] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_278 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 278) (let B := actualBounds nodes; (p-1)*(1-((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 278 (by change 278 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 278) (v278 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_278] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_326 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 326) (let B := actualBounds nodes; (p-1)*(p-2)*((1-2*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar))/6+(3-p)*max (1-3*((thetaQ : ℝ) * (normalizedModel p tau mu).nStar)) 0/24)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 326 (by change 326 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 326) (v326 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_326] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_334 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 334) (let B := actualBounds nodes; (p-1)/p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 334 (by change 334 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 334) (v334 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_334] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_370 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 370) (let B := actualBounds nodes; (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).d^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 370 (by change 370 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 370) (v370 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_370] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_377 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 377) (let B := actualBounds nodes; (normalizedModel p tau mu).A * selected1 B * (normalizedModel p tau mu).u^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 377 (by change 377 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 377) (v377 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_377] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_403 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 403) (let B := actualBounds nodes; (p-1)*(1-(thetaQ : ℝ))/2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 403 (by change 403 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 403) (v403 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_403] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_451 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 451) (let B := actualBounds nodes; (p-1)*(p-2)*((1-2*(thetaQ : ℝ))/6+(3-p)*max (1-3*(thetaQ : ℝ)) 0/24)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 451 (by change 451 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 451) (v451 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_451] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_459 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 459) (let B := actualBounds nodes; (p-1)/p) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 459 (by change 459 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 459) (v459 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_459] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_495 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    Contains (boundsAt (nodes.take 503) 495) (let B := actualBounds nodes; mu * selected2 B * (normalizedModel p tau mu).a^(p-2)) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 495 (by change 495 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 495) (v495 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_495] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
private theorem template_root_node {nodes : List Node} {thetaQ : ℚ} {i j : Fin 503}
    (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hroot : (skeleton (actualBounds nodes) thetaQ)[j.val]? =
      some ⟨.rootHalf i.val, actualBounds nodes j⟩) :
    ∃ node : Node, nodes[j.val]? = some node ∧ node.operation = .rootHalf i.val ∧
      node.bounds = actualBounds nodes j := by
  have he : (nodes.take 503).map eraseWitness = skeleton (actualBounds nodes) thetaQ :=
    of_decide_eq_true hshape
  have hh := congrArg (fun xs : List Node => xs[j.val]?) he
  rw [hroot] at hh
  rw [List.getElem?_map, List.getElem?_take_of_lt j.isLt] at hh
  cases hn : nodes[j.val]? with
  | none => simp [hn] at hh
  | some node =>
      have hnode : eraseWitness node = ⟨.rootHalf i.val, actualBounds nodes j⟩ := by
        simpa [hn] using hh
      have hbounds : node.bounds = actualBounds nodes j := congrArg Node.bounds hnode
      have hop : erasePowerWitnesses node.operation = .rootHalf i.val :=
        congrArg Node.operation hnode
      have hop' : node.operation = .rootHalf i.val := by
        cases h : node.operation <;> simp_all [erasePowerWitnesses]
      exact ⟨node, rfl, hop', hbounds⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
private theorem projected_root_lower {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    {thetaQ : ℚ} {i j : Fin 503} {D : ℝ}
    (hcheck : graphCheck I nodes guards = true)
    (hshape : projectedTemplateCheck nodes thetaQ = true) (hij : i.val < j.val)
    (hroot : (skeleton (actualBounds nodes) thetaQ)[j.val]? =
      some ⟨.rootHalf i.val, actualBounds nodes j⟩)
    (hdisc : Contains (actualBounds nodes i) D) :
    0 ≤ lo (actualBounds nodes) j ∧ (lo (actualBounds nodes) j)^2 ≤ D := by
  obtain ⟨node, hn, hop, hbounds⟩ := template_root_node hshape hroot
  have hdisc' : Contains (((nodes.take j.val).map Node.bounds).getD i.val ⟨0,0⟩) D := by
    change Contains (boundsAt (nodes.take j.val) i.val) D
    rw [boundsAt_take nodes hij]
    exact hdisc
  have hh := checked_root_lower_square hcheck hn hop hdisc'
  simpa only [hbounds, lo] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
private theorem original_root0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    let B := actualBounds nodes
    0 ≤ lo B 219 ∧ (lo B 219)^2 ≤ (lo B 157)^2 - (hi B 183)^2/(lo B 134*(lo B 193)^2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 218 (by change 218 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 218) (v218 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes (by decide : 218 < 503)] at hb
  change Contains (actualBounds nodes 218) (v217 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_217] at hb
  exact projected_root_lower hcheck hshape (by decide : (218 : Fin 503).val < (219 : Fin 503).val)
    (by rfl) hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
private theorem original_root1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    let B := actualBounds nodes
    0 ≤ lo B 354 ∧ (lo B 354)^2 ≤ (lo B 278)^2 - (hi B 326)^2/(lo B 255*(lo B 334)^2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 353 (by change 353 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 353) (v353 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes (by decide : 353 < 503)] at hb
  change Contains (actualBounds nodes 353) (v352 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_352] at hb
  exact projected_root_lower hcheck hshape (by decide : (353 : Fin 503).val < (354 : Fin 503).val)
    (by rfl) hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
private theorem original_root2 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    let B := actualBounds nodes
    0 ≤ lo B 479 ∧ (lo B 479)^2 ≤ (lo B 403)^2 - (hi B 451)^2/(lo B 380*(lo B 459)^2) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 478 (by change 478 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 478) (v478 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [boundsAt_take nodes (by decide : 478 < 503)] at hb
  change Contains (actualBounds nodes 478) (v477 (actualBounds nodes) thetaQ p tau mu) at hb
  rw [model_477] at hb
  exact projected_root_lower hcheck hshape (by decide : (478 : Fin 503).val < (479 : Fin 503).val)
    (by rfl) hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame
set_option maxRecDepth 65536
private theorem projected_guard_lower {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck I nodes guards = true) (label : Fin 43) (i : Fin 503)
    (hg : (⟨label, i.val⟩ : NamedGuard) ∈ guards) :
    guardHolds label (lo (actualBounds nodes) i) := by
  exact checked_guard_lower hcheck ⟨label, i.val⟩ hg
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private noncomputable def curvatureHalfWeight (p v : ℝ) : ℝ :=
  (p - 1) * (1 - v) / 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private noncomputable def curvatureLowerAlpha (p v : ℝ) : ℝ :=
  (p - 1) * (p - 2) * ((1 - 2 * v) / 6 + (3 - p) * max (1 - 3 * v) 0 / 24)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private noncomputable def curvatureUpperAlpha (p v : ℝ) : ℝ :=
  (p - 1) * (p - 2) * (2 * v - 1) / 6
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private theorem chord_pos {z t : ℝ} (hz : z < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * z := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  nlinarith [mul_pos htpos (sub_pos.mpr hz), ht.2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private theorem skew_eq_moment {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) (v : ℝ) :
    skewPowerRemainder p v t 1 = (p - 1) * signedChordMoment v (p - 2) 0 (1 - t) := by
  rw [skewPowerRemainder_integral hp]
  unfold signedChordMoment
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
  have hn : 0 ≤ 1 + r * (t - 1) := by
    nlinarith [mul_nonneg hr.1 ht, hr.2]
  dsimp only
  rw [abs_of_nonneg hn, show 1 + r * (t - 1) = 1 - r * (1 - t) by ring]
  simp only [pow_zero, mul_one]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private theorem first_moment_negative_parameter {v a z : ℝ}
    (ha : a ≤ 1) (hv : 0 ≤ v) (hz : z ≤ 0) :
    min 0 ((1 - 2 * v) / 6) ≤ signedChordMoment v (a - 1) 1 z := by
  let W : ℝ → ℝ := fun t => (1 - (1 + v) * t) * t
  let h : ℝ → ℝ := fun t => (1 - t * z) ^ (a - 1)
  let c : ℝ := 1 / (1 + v)
  have hvp : 0 < 1 + v := by linarith
  have hc : c ∈ Ioc (0 : ℝ) 1 := by
    dsimp only [c]
    exact ⟨one_div_pos.mpr hvp, (div_le_one hvp).mpr (by linarith)⟩
  have hcut : (1 + v) * c = 1 := by dsimp only [c]; field_simp
  have hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t := by
    intro t ht
    dsimp only [W]
    apply mul_nonneg _ ht.1.le
    nlinarith [mul_pos hvp (sub_pos.mpr ht.2)]
  have hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0 := by
    intro t ht
    dsimp only [W]
    apply mul_nonpos_of_nonpos_of_nonneg _ (hc.1.trans ht.1).le
    nlinarith [mul_pos hvp (sub_pos.mpr ht.1)]
  have hanti : AntitoneOn h (Ioc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [h]
    apply Real.rpow_le_rpow_of_nonpos (chord_pos (by linarith) ⟨hx.1.le, hx.2⟩)
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hz]
    · linarith
  have hWc : Continuous W := by dsimp only [W]; fun_prop
  have hbase : Continuous (fun t : ℝ => 1 - t * z) := by fun_prop
  have hh : ContinuousOn h (Icc (0 : ℝ) 1) :=
    hbase.continuousOn.rpow_const (fun t ht => Or.inl (chord_pos (by linarith) ht).ne')
  have hW : IntervalIntegrable W volume 0 1 := hWc.intervalIntegrable _ _
  have hWh : IntervalIntegrable (fun t => W t * h t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hWc.continuousOn.mul hh)
  have hmass : (∫ t in (0 : ℝ)..1, W t) = (1 - 2 * v) / 6 := by
    calc
      _ = signedChordMoment v 0 1 0 := by simp [signedChordMoment, W]
      _ = _ := by rw [signedChordMoment_zero]; norm_num; ring
  have hb := integral_sign_change_antitone hc hleft hright hanti hW hWh
  have hnonneg : 0 ≤ h c := Real.rpow_nonneg (chord_pos (by linarith) ⟨hc.1.le, hc.2⟩).le _
  have hle : h c ≤ 1 := by
    have hbasec : (1 : ℝ) ≤ 1 - c * z := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.1.le hz]
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hbasec (by linarith : a - 1 ≤ 0)
  have hmin : min 0 ((1 - 2 * v) / 6) ≤ h c * ((1 - 2 * v) / 6) := by
    by_cases hm : 0 ≤ (1 - 2 * v) / 6
    · rw [min_eq_left hm]
      exact mul_nonneg hnonneg hm
    · have hm' : (1 - 2 * v) / 6 ≤ 0 := le_of_not_ge hm
      rw [min_eq_right hm']
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hle hm'
  rw [hmass] at hb
  convert! hmin.trans hb using 1
  simp only [signedChordMoment, pow_one, W, h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private theorem moment_linear_above {v a t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hv : 0 ≤ v) (ht : 1 ≤ t) :
    (1 - v) / 2 + a * min 0 ((1 - 2 * v) / 6) * (t - 1) ≤
      signedChordMoment v a 0 (1 - t) := by
  let m : ℝ := min 0 ((1 - 2 * v) / 6)
  let F : ℝ → ℝ := fun u => signedChordMoment v a 0 (1 - u) - a * m * (u - 1)
  have hd (u : ℝ) (hu : 1 ≤ u) :
      HasDerivAt F (a * (signedChordMoment v (a - 1) 1 (1 - u) - m)) u := by
    have hcomp := (hasDerivAt_signedChordMoment v a 0 (by linarith : 1 - u < 1)).comp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    have hlinear := ((hasDerivAt_id u).sub_const 1).const_mul (a * m)
    convert! hcomp.sub hlinear using 1
    norm_num
    ring
  have hn (u : ℝ) (hu : 1 ≤ u) :
      0 ≤ a * (signedChordMoment v (a - 1) 1 (1 - u) - m) := by
    exact mul_nonneg ha0 (sub_nonneg.mpr (first_moment_negative_parameter ha1 hv (by linarith)))
  have hmono : MonotoneOn F (Ici (1 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    · intro u hu
      exact (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hd u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      exact hn u (interior_subset hu)
  have h01 := hmono (by simp) ht ht
  dsimp only [F] at h01
  rw [show (1 : ℝ) - 1 = 0 by ring, signedChordMoment_zero] at h01
  norm_num at h01
  dsimp only [m] at h01
  linarith only [h01]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private theorem continuous_skew_first {p : ℝ} (hp : 2 < p) (v : ℝ) :
    Continuous (fun t : ℝ => skewPowerRemainder p v t 1) := by
  change Continuous (fun t : ℝ => powerRemainder p t 1 - v * powerRemainder p 1 t)
  exact ((continuous_powerRemainder hp).comp (continuous_id.prodMk continuous_const)).sub
    (continuous_const.mul
      ((continuous_powerRemainder hp).comp (continuous_const.prodMk continuous_id)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private theorem skewPowerRemainder_projected_lower {p v t : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (ht : 0 ≤ t) :
    curvatureHalfWeight p v - curvatureLowerAlpha p v * max (1 - t) 0 ≤
      skewPowerRemainder p v t 1 := by
  have hpos (u : ℝ) (hu : 0 < u) :
      curvatureHalfWeight p v - curvatureLowerAlpha p v * max (1 - u) 0 ≤
        skewPowerRemainder p v u 1 := by
    rw [skew_eq_moment hp hu.le]
    by_cases hu1 : u ≤ 1
    · have hz0 : 0 ≤ 1 - u := by linarith
      have hz1 : 1 - u < 1 := by linarith
      have hm := signedChordMoment_quadratic_lower (by linarith : 0 < p - 2)
        (by linarith : p - 2 ≤ 1) hv0 hz0 hz1
      have hzsq : (1 - u) ^ 2 ≤ 1 - u := by nlinarith
      have hloss : (1 - 3 * v) * (1 - u) ^ 2 ≤ max (1 - 3 * v) 0 * (1 - u) := by
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hzsq (le_max_right _ _))
      have hc : 0 ≤ (p - 1) * (p - 2) * (3 - p) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hcLoss := mul_le_mul_of_nonneg_left hloss hc
      have hm' := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1)
      rw [max_eq_left hz0]
      dsimp only [curvatureHalfWeight, curvatureLowerAlpha]
      nlinarith only [hcLoss, hm']
    · have hu1' : 1 ≤ u := (lt_of_not_ge hu1).le
      have hm := moment_linear_above (by linarith : 0 ≤ p - 2)
        (by linarith : p - 2 ≤ 1) (by linarith : 0 ≤ v) hu1'
      rw [min_eq_left (by linarith : 0 ≤ (1 - 2 * v) / 6)] at hm
      rw [max_eq_right (by linarith : 1 - u ≤ 0)]
      dsimp only [curvatureHalfWeight]
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1)]
  have hcont : Continuous (fun u : ℝ => curvatureHalfWeight p v -
      curvatureLowerAlpha p v * max (1 - u) 0) := by fun_prop
  exact le_on_closure hpos hcont.continuousOn (continuous_skew_first hp v).continuousOn
    (by rw [closure_Ioi]; convert! ht using 1 : t ∈ closure (Ioi (0 : ℝ)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set MeasureTheory
private theorem skewPowerRemainder_projected_upper {p v t : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (ht : 0 ≤ t) :
    curvatureHalfWeight p v - curvatureUpperAlpha p v * max (t - 1) 0 ≤
      skewPowerRemainder p v t 1 := by
  have hpos (u : ℝ) (hu : 0 < u) :
      curvatureHalfWeight p v - curvatureUpperAlpha p v * max (u - 1) 0 ≤
        skewPowerRemainder p v u 1 := by
    rw [skew_eq_moment hp hu.le]
    by_cases hu1 : u ≤ 1
    · have hm := signedChordMoment_quadratic_lower (by linarith : 0 < p - 2)
        (by linarith : p - 2 ≤ 1) (by linarith : (1 / 4 : ℝ) ≤ v)
        (by linarith : 0 ≤ 1 - u) (by linarith : 1 - u < 1)
      have hlin : 0 ≤ -(p - 2) * (1 - 2 * v) * (1 - u) :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
      have hquad : 0 ≤ -(p - 2) * (1 - (p - 2)) * (1 - 3 * v) * (1 - u) ^ 2 := by
        apply mul_nonneg _ (sq_nonneg _)
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
      rw [max_eq_right (by linarith : u - 1 ≤ 0)]
      dsimp only [curvatureHalfWeight]
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1),
        mul_nonneg (by linarith : 0 ≤ p - 1) hlin,
        mul_nonneg (by linarith : 0 ≤ p - 1) hquad]
    · have hu1' : 1 ≤ u := (lt_of_not_ge hu1).le
      have hm := moment_linear_above (by linarith : 0 ≤ p - 2)
        (by linarith : p - 2 ≤ 1) (by linarith : 0 ≤ v) hu1'
      rw [min_eq_right (by linarith : (1 - 2 * v) / 6 ≤ 0)] at hm
      rw [max_eq_left (by linarith : 0 ≤ u - 1)]
      dsimp only [curvatureHalfWeight, curvatureUpperAlpha]
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ p - 1)]
  have hcont : Continuous (fun u : ℝ => curvatureHalfWeight p v -
      curvatureUpperAlpha p v * max (u - 1) 0) := by fun_prop
  exact le_on_closure hpos hcont.continuousOn (continuous_skew_first hp v).continuousOn
    (by rw [closure_Ioi]; convert! ht using 1 : t ∈ closure (Ioi (0 : ℝ)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_variance_identity (pi t : Fin 3 → ℝ) (mu : ℝ)
    (hsum : ∑ i, pi i = 1) (hmean : ∑ i, pi i * t i = mu) :
    (∑ i, pi i * (t i - mu) ^ 2) =
      (∑ i, pi i * (t i - 1) ^ 2) - (1 - mu) ^ 2 := by
  have hleft (i : Fin 3) : pi i * (t i - mu) ^ 2 =
      pi i * (t i) ^ 2 - 2 * mu * (pi i * t i) + mu ^ 2 * pi i := by ring
  have hright (i : Fin 3) : pi i * (t i - 1) ^ 2 =
      pi i * (t i) ^ 2 - 2 * (pi i * t i) + pi i := by ring
  simp_rw [hleft, hright]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum, hmean]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_quadratic_guard {A B alpha d : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hguard : alpha ^ 2 ≤ 4 * A * B) :
    alpha * d ≤ A + B * d ^ 2 := by
  have hprod : 0 ≤ 4 * B * (A + B * d ^ 2 - alpha * d) := by
    nlinarith only [sq_nonneg (2 * B * d - alpha), hguard]
  by_contra hn
  have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 4 * B)
    (sub_neg.mpr (lt_of_not_ge hn))
  linarith only [hprod, hneg]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_charged_bound
    (pi t d c : Fin 3 → ℝ) (mu H alpha k g m0 : ℝ)
    (hpi : ∀ i, 0 ≤ pi i) (hsum : ∑ i, pi i = 1)
    (hmean : ∑ i, pi i * t i = mu) (hd : ∀ i, 0 ≤ d i)
    (hdsq : ∀ i, (d i) ^ 2 ≤ (t i - 1) ^ 2)
    (hcharge : ∀ i, d i * (t i - 1) ^ 2 = (d i) ^ 3)
    (hpoint : ∀ i, H - alpha * d i ≤ c i)
    (hk : 0 < k) (hkH : k ≤ H) (hg : 0 < g) (hm0 : 0 < m0)
    (hmass : ∀ i, m0 ≤ pi i)
    (hpoly : alpha ^ 2 ≤ 4 * k * (H - k) * g ^ 2 * m0)
    (hreserve : g * (∑ i, pi i * (d i) ^ 2) ≤ 1 - mu) :
    k * (∑ i, pi i * (t i - mu) ^ 2) ≤ ∑ i, pi i * c i * (t i - 1) ^ 2 := by
  let Q2 : ℝ := ∑ i, pi i * (t i - 1) ^ 2
  let Qc : ℝ := ∑ i, pi i * (d i) ^ 2
  let Q3 : ℝ := ∑ i, pi i * (d i) ^ 3
  have hQc0 : 0 ≤ Qc := Finset.sum_nonneg fun i _ => mul_nonneg (hpi i) (sq_nonneg _)
  have hQc2 : Qc ≤ Q2 := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hdsq i) (hpi i)
  have hA : 0 ≤ H - k := sub_nonneg.mpr hkH
  have hB : 0 < k * g ^ 2 * m0 := by positivity
  have hsmall (i : Fin 3) : m0 * (d i) ^ 2 ≤ Qc := by
    apply le_trans (mul_le_mul_of_nonneg_right (hmass i) (sq_nonneg _))
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hpi j) (sq_nonneg _))
      (Finset.mem_univ i)
  have hdelta (i : Fin 3) : alpha * d i ≤ H - k + k * g ^ 2 * Qc := by
    have hg' : alpha ^ 2 ≤ 4 * (H - k) * (k * g ^ 2 * m0) := by
      nlinarith only [hpoly]
    have hq := projection_quadratic_guard hA hB hg' (d := d i)
    have ht := mul_le_mul_of_nonneg_left (hsmall i) (by positivity : 0 ≤ k * g ^ 2)
    nlinarith only [hq, ht]
  have hQ3 : alpha * Q3 ≤ (H - k + k * g ^ 2 * Qc) * Qc := by
    calc
      _ = ∑ i, alpha * (pi i * (d i) ^ 3) := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (H - k + k * g ^ 2 * Qc) * (pi i * (d i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _hi
        convert! mul_le_mul_of_nonneg_right (hdelta i)
          (mul_nonneg (hpi i) (sq_nonneg (d i))) using 1 <;> ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hcost : H * Q2 - alpha * Q3 ≤ ∑ i, pi i * c i * (t i - 1) ^ 2 := by
    calc
      _ = ∑ i, (H * (pi i * (t i - 1) ^ 2) - alpha * (pi i * (d i) ^ 3)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _hi
        have hc := mul_le_mul_of_nonneg_left (hpoint i)
          (mul_nonneg (hpi i) (sq_nonneg (t i - 1)))
        calc
          _ = pi i * (H - alpha * d i) * (t i - 1) ^ 2 := by
            rw [← hcharge i]
            ring
          _ ≤ _ := by nlinarith only [hc]
  have hres : g * Qc ≤ 1 - mu := hreserve
  have hres0 : 0 ≤ 1 - mu := le_trans (mul_nonneg hg.le hQc0) hres
  have hsquare : g ^ 2 * Qc ^ 2 ≤ (1 - mu) ^ 2 := by
    have ht := mul_nonneg (sub_nonneg.mpr hres)
      (add_nonneg hres0 (mul_nonneg hg.le hQc0))
    nlinarith only [ht]
  have ha := mul_le_mul_of_nonneg_left hQc2 hA
  have hb := mul_le_mul_of_nonneg_left hsquare hk.le
  rw [projection_variance_identity pi t mu hsum hmean]
  change k * (Q2 - (1 - mu) ^ 2) ≤ _
  nlinarith only [hcost, hQ3, ha, hb]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_fallback_bound (pi t c : Fin 3 → ℝ) (mu k : ℝ)
    (hpi : ∀ i, 0 ≤ pi i) (hsum : ∑ i, pi i = 1)
    (hmean : ∑ i, pi i * t i = mu) (hk : 0 ≤ k) (hc : ∀ i, k ≤ c i) :
    k * (∑ i, pi i * (t i - mu) ^ 2) ≤ ∑ i, pi i * c i * (t i - 1) ^ 2 := by
  rw [projection_variance_identity pi t mu hsum hmean]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (hc i) (mul_nonneg (hpi i) (sq_nonneg (t i - 1)))
  have hsub := mul_nonneg hk (sq_nonneg (1 - mu))
  have heq : (∑ i, k * (pi i * (t i - 1) ^ 2)) =
      k * (∑ i, pi i * (t i - 1) ^ 2) := (Finset.mul_sum _ _ _).symm
  have hcomm : (∑ i, c i * (pi i * (t i - 1) ^ 2)) =
      ∑ i, pi i * c i * (t i - 1) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [heq, hcomm] at hh
  nlinarith only [hh, hsub]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private noncomputable def projectionWeights (p : ℝ) (Y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (Y i) ^ p
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private noncomputable def projectionRatios (X Y : Fin 3 → ℝ) (i : Fin 3) : ℝ := X i / Y i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_power_two (p : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ (p - 2) * y ^ 2 = y ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_add hy]
  congr 1
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_ratio_square (p mu : ℝ) {x y : ℝ} (hy : 0 < y) :
    y ^ p * (x / y - mu) ^ 2 = y ^ (p - 2) * (x - mu * y) ^ 2 := by
  rw [← projection_power_two p hy]
  field_simp [hy.ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_weight_sum (p : ℝ) (Y : Fin 3 → ℝ)
    (hY : ∀ i, 0 < Y i) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1) :
    ∑ i, projectionWeights p Y i = 1 := by
  convert hYp using 1
  unfold _root_.HlawkaSchatten.DiagonalConstruction.powerSum projectionWeights
  apply Finset.sum_congr rfl
  intro i _hi
  rw [abs_of_pos (hY i)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_mean (p : ℝ) (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i) :
    (∑ i, projectionWeights p Y i * projectionRatios X Y i) = _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X := by
  unfold _root_.HlawkaSchatten.DiagonalConstruction.powerPair projectionWeights projectionRatios
  apply Finset.sum_congr rfl
  intro i _hi
  rw [abs_of_pos (hY i), ← projection_power_two p (hY i)]
  field_simp [(hY i).ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_cost {p : ℝ} (hp : 2 < p) (v : ℝ)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1) :
    (∑ i, projectionWeights p Y i *
      skewPowerRemainder p v (projectionRatios X Y i) 1 * (projectionRatios X Y i - 1) ^ 2) =
      (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y) := by
  rw [← sum_skewPowerRemainder_eq_unitDefects hp v X Y hXp hYp]
  apply Finset.sum_congr rfl
  intro i _hi
  have hs := skewPowerRemainder_scale hp (hY i).le v (X i / Y i) 1
  rw [mul_div_cancel₀ _ (hY i).ne', mul_one] at hs
  dsimp only [projectionWeights, projectionRatios]
  rw [hs, ← projection_power_two p (hY i)]
  field_simp [(hY i).ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_defect {p : ℝ} (hp : 2 < p)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1) :
    (∑ i, projectionWeights p Y i *
      powerRemainder p (projectionRatios X Y i) 1 * (projectionRatios X Y i - 1) ^ 2) =
      1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X := by
  simpa only [skewPowerRemainder, zero_mul, sub_zero] using
    projection_cost hp 0 X Y hY hXp hYp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_variance (p : ℝ) (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i) :
    (∑ i, projectionWeights p Y i * (projectionRatios X Y i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) ^ 2) =
      ∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _hi
  exact projection_ratio_square p (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) (hY i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_coordinate_le_one {p : ℝ} (hp : 0 < p)
    (X : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (i : Fin 3) :
    X i ≤ 1 := by
  have hsum : ∑ j, (X j) ^ p = 1 := by
    convert hXp using 1
    unfold _root_.HlawkaSchatten.DiagonalConstruction.powerSum
    apply Finset.sum_congr rfl
    intro j _hj
    rw [abs_of_nonneg (hX j)]
  have hle : (X i) ^ p ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hX j) p) (Finset.mem_univ i)
  by_contra hn
  have hgt := Real.one_lt_rpow (lt_of_not_ge hn) hp
  linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_remainder_mono {p a b : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (hab : a ≤ b) : powerRemainder p a 1 ≤ powerRemainder p b 1 := by
  have hr (x : ℝ) : Continuous (fun t : ℝ => (1 - t) * |1 + t * (x - 1)| ^ (p - 2)) := by
    exact (continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num) (hr a |>.intervalIntegrable _ _)
    (hr b |>.intervalIntegrable _ _)
  intro t ht
  have hbasea : 0 ≤ 1 + t * (a - 1) := by
    nlinarith [mul_nonneg ht.1 ha, ht.2]
  have hbaseb : 0 ≤ 1 + t * (b - 1) := by
    nlinarith [mul_nonneg ht.1 (le_trans ha hab), ht.2]
  rw [abs_of_nonneg hbasea, abs_of_nonneg hbaseb]
  apply mul_le_mul_of_nonneg_left _ (by linarith [ht.2])
  exact Real.rpow_le_rpow hbasea (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hab)])
    (by linarith)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_remainder_zero {p : ℝ} (hp : 2 < p) :
    powerRemainder p 0 1 = (p - 1) / p := by
  simpa only [skewPowerRemainder, zero_mul, sub_zero, Real.one_rpow, mul_one, sub_zero] using
    skewPowerRemainder_zero_left hp (by norm_num : (0 : ℝ) ≤ 1) 0
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_charge_facts (lower : Bool) (t : ℝ) :
    let d := if lower then max (1 - t) 0 else max (t - 1) 0
    0 ≤ d ∧ d ^ 2 ≤ (t - 1) ^ 2 ∧ d * (t - 1) ^ 2 = d ^ 3 := by
  cases lower
  · change 0 ≤ max (t - 1) 0 ∧ (max (t - 1) 0) ^ 2 ≤ (t - 1) ^ 2 ∧
      max (t - 1) 0 * (t - 1) ^ 2 = (max (t - 1) 0) ^ 3
    by_cases ht : 1 ≤ t
    · rw [max_eq_left (sub_nonneg.mpr ht)]
      exact ⟨sub_nonneg.mpr ht, le_refl _, by ring⟩
    · rw [max_eq_right (by linarith)]
      exact ⟨le_refl _, by nlinarith only [sq_nonneg (t - 1)], by ring⟩
  · change 0 ≤ max (1 - t) 0 ∧ (max (1 - t) 0) ^ 2 ≤ (t - 1) ^ 2 ∧
      max (1 - t) 0 * (t - 1) ^ 2 = (max (1 - t) 0) ^ 3
    by_cases ht : t ≤ 1
    · rw [max_eq_left (sub_nonneg.mpr ht)]
      exact ⟨sub_nonneg.mpr ht, by nlinarith only [sq_nonneg (t - 1)], by ring⟩
    · rw [max_eq_right (by linarith)]
      exact ⟨le_refl _, by nlinarith only [sq_nonneg (t - 1)], by ring⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_reserve {p : ℝ} (hp : 2 < p)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1) (lower : Bool) :
    (if lower then (p - 1) / p else (p - 1) / 2) *
      (∑ i, projectionWeights p Y i *
        (if lower then max (1 - projectionRatios X Y i) 0 else max (projectionRatios X Y i - 1) 0) ^ 2) ≤
      1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X := by
  rw [← projection_defect hp X Y hY hXp hYp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _hi
  have ht : 0 ≤ projectionRatios X Y i := div_nonneg (hX i) (hY i).le
  have hpi : 0 ≤ projectionWeights p Y i := Real.rpow_nonneg (hY i).le _
  cases lower
  · change ((p - 1) / 2) * (projectionWeights p Y i *
      (max (projectionRatios X Y i - 1) 0) ^ 2) ≤
        projectionWeights p Y i * powerRemainder p (projectionRatios X Y i) 1 *
          (projectionRatios X Y i - 1) ^ 2
    by_cases hti : 1 ≤ projectionRatios X Y i
    · rw [max_eq_left (sub_nonneg.mpr hti)]
      have hh := projection_remainder_mono hp (by norm_num : (0 : ℝ) ≤ 1) hti
      rw [powerRemainder_self, abs_one, Real.one_rpow, mul_one] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh
        (mul_nonneg hpi (sq_nonneg (projectionRatios X Y i - 1)))]
    · rw [max_eq_right (by linarith)]
      have hh := powerRemainder_nonneg (by linarith : 1 ≤ p) (projectionRatios X Y i) 1
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        mul_nonneg (mul_nonneg hpi hh) (sq_nonneg (projectionRatios X Y i - 1))
  · change ((p - 1) / p) * (projectionWeights p Y i *
      (max (1 - projectionRatios X Y i) 0) ^ 2) ≤
        projectionWeights p Y i * powerRemainder p (projectionRatios X Y i) 1 *
          (projectionRatios X Y i - 1) ^ 2
    have hh := projection_remainder_mono hp (a := 0) (by norm_num) ht
    rw [projection_remainder_zero hp] at hh
    have hd : (max (1 - projectionRatios X Y i) 0) ^ 2 ≤
        (projectionRatios X Y i - 1) ^ 2 :=
      (projection_charge_facts true (projectionRatios X Y i)).2.1
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have hg : 0 ≤ (p - 1) / p := (div_pos hp1 hp0).le
    have h1 := mul_le_mul_of_nonneg_left hd (mul_nonneg hg hpi)
    have h2 := mul_le_mul_of_nonneg_left hh
      (mul_nonneg hpi (sq_nonneg (projectionRatios X Y i - 1)))
    nlinarith only [h1, h2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem projection_support_lift {p : ℝ} (hp : 2 < p) (v k : ℝ)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hbound : k * (∑ i, projectionWeights p Y i *
        (projectionRatios X Y i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) ^ 2) ≤
      ∑ i, projectionWeights p Y i * skewPowerRemainder p v (projectionRatios X Y i) 1 *
        (projectionRatios X Y i - 1) ^ 2) :
    k * (∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2) ≤
      (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y) := by
  rw [← projection_variance p X Y hY, ← projection_cost hp v X Y hY hXp hYp]
  exact hbound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_projected_variance_lower {p v k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureLowerAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / p) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p) :
    k * (∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2) ≤
      (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  apply projection_support_lift hp v k X Y hY hXp hYp
  apply projection_charged_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => max (1 - projectionRatios X Y i) 0)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1)
    (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) (curvatureHalfWeight p v) (curvatureLowerAlpha p v) k
    ((p - 1) / p) m0
  · intro i
    exact Real.rpow_nonneg (hY i).le p
  · exact projection_weight_sum p Y hY hYp
  · exact projection_mean p X Y hY
  · intro i
    exact le_max_right _ _
  · intro i
    exact (projection_charge_facts true (projectionRatios X Y i)).2.1
  · intro i
    exact (projection_charge_facts true (projectionRatios X Y i)).2.2
  · intro i
    exact skewPowerRemainder_projected_lower hp hp3 hv0 hv1 (div_nonneg (hX i) (hY i).le)
  · exact hk
  · exact hkH
  · exact div_pos hp1 hp0
  · exact hm0
  · exact hmass
  · exact hpoly
  · exact projection_reserve hp X Y hX hY hXp hYp true
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_projected_variance_upper {p v k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureUpperAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / 2) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p) :
    k * (∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2) ≤
      (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y) := by
  have hp1 : 0 < p - 1 := by linarith
  apply projection_support_lift hp v k X Y hY hXp hYp
  apply projection_charged_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => max (projectionRatios X Y i - 1) 0)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1)
    (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) (curvatureHalfWeight p v) (curvatureUpperAlpha p v) k
    ((p - 1) / 2) m0
  · intro i
    exact Real.rpow_nonneg (hY i).le p
  · exact projection_weight_sum p Y hY hYp
  · exact projection_mean p X Y hY
  · intro i
    exact le_max_right _ _
  · intro i
    exact (projection_charge_facts false (projectionRatios X Y i)).2.1
  · intro i
    exact (projection_charge_facts false (projectionRatios X Y i)).2.2
  · intro i
    exact skewPowerRemainder_projected_upper hp hp3 hv0 hv1 (div_nonneg (hX i) (hY i).le)
  · exact hk
  · exact hkH
  · exact div_pos hp1 (by norm_num)
  · exact hm0
  · exact hmass
  · exact hpoly
  · exact projection_reserve hp X Y hX hY hXp hYp false
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_projected_fallback_lower {p v : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hk : 0 ≤ curvatureHalfWeight p v - curvatureLowerAlpha p v)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1) :
    (curvatureHalfWeight p v - curvatureLowerAlpha p v) *
      (∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2) ≤
      (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y) := by
  apply projection_support_lift hp v _ X Y hY hXp hYp
  apply projection_fallback_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1) (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X)
    (curvatureHalfWeight p v - curvatureLowerAlpha p v)
  · intro i
    exact Real.rpow_nonneg (hY i).le p
  · exact projection_weight_sum p Y hY hYp
  · exact projection_mean p X Y hY
  · exact hk
  · intro i
    have ht : 0 ≤ projectionRatios X Y i := div_nonneg (hX i) (hY i).le
    have hpoint := skewPowerRemainder_projected_lower hp hp3 hv0 hv1 ht
    have ha : 0 ≤ curvatureLowerAlpha p v := by
      have h1 : 0 ≤ p - 1 := by linarith
      have h2 : 0 ≤ p - 2 := by linarith
      have h3 : 0 ≤ 1 - 2 * v := by linarith
      have h4 : 0 ≤ 3 - p := by linarith
      unfold curvatureLowerAlpha
      positivity
    have hmax : max (1 - projectionRatios X Y i) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hmax ha
    nlinarith only [hpoint, hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_projected_fallback_upper {p v y0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hy0 : 0 < y0)
    (hk : 0 ≤ curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, y0 ≤ Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1) :
    (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1)) *
      (∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2) ≤
      (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y) := by
  have hYP (i : Fin 3) : 0 < Y i := lt_of_lt_of_le hy0 (hY i)
  have hp0 : 0 < p := by linarith
  have hy01 : y0 ≤ 1 := le_trans (hY 0)
    (projection_coordinate_le_one hp0 Y (fun i => (hYP i).le) hYp 0)
  apply projection_support_lift hp v _ X Y hYP hXp hYp
  apply projection_fallback_bound (projectionWeights p Y) (projectionRatios X Y)
    (fun i => skewPowerRemainder p v (projectionRatios X Y i) 1) (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X)
    (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1))
  · intro i
    exact Real.rpow_nonneg (hYP i).le p
  · exact projection_weight_sum p Y hYP hYp
  · exact projection_mean p X Y hYP
  · exact hk
  · intro i
    have ht : 0 ≤ projectionRatios X Y i := div_nonneg (hX i) (hYP i).le
    have hpoint := skewPowerRemainder_projected_upper hp hp3 hv0 hv1 ht
    have ha : 0 ≤ curvatureUpperAlpha p v := by
      have h1 : 0 ≤ p - 1 := by linarith
      have h2 : 0 ≤ p - 2 := by linarith
      have h3 : 0 ≤ 2 * v - 1 := by linarith
      unfold curvatureUpperAlpha
      positivity
    have htbound : projectionRatios X Y i ≤ 1 / y0 := by
      apply le_trans (div_le_div_of_nonneg_right
        (projection_coordinate_le_one hp0 X hX hXp i) (hYP i).le)
      exact one_div_le_one_div_of_le hy0 (hY i)
    have hcut : 0 ≤ 1 / y0 - 1 := sub_nonneg.mpr ((one_le_div hy0).mpr hy01)
    have hmax : max (projectionRatios X Y i - 1) 0 ≤ 1 / y0 - 1 :=
      max_le (by linarith) hcut
    have hh := mul_le_mul_of_nonneg_left hmax ha
    nlinarith only [hpoint, hh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem physical_projected_lift {p v n m A theta k : ℝ}
    (hp : 2 < p) (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A)
    (hratio : v * n = theta * m) (X Y : Fin 3 → ℝ)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hbound : k * (∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2) ≤
      (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y)) :
    ∃ f : ℝ, (A * k / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  refine ⟨n * (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X - 1), ?_⟩
  have he : (∑ i, (Y i) ^ (p - 2) *
      (n * (X i - Y i) - n * (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X - 1) * Y i) ^ 2) =
      n ^ 2 * (∑ i, (Y i) ^ (p - 2) * (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [he]
  calc
    _ = A * n * (k * (∑ i, (Y i) ^ (p - 2) *
        (X i - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X * Y i) ^ 2)) := by
      field_simp [hn.ne']
      <;> ring
    _ ≤ A * n * ((1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X) - v * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hA hn.le)
    _ = _ := by
      rw [normSupportDefect_of_unit_smul hp hn hm X Y hXp hYp,
        normSupportDefect_of_unit_smul hp hm hn Y X hYp hXp]
      have hscale := congrArg (fun t : ℝ => A * t * (1 - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y)) hratio
      nlinarith only [hscale]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_physical_lower {p v n m A theta k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureLowerAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / p) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p)
    : ∃ f : ℝ,
      (A * k / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_variance_lower hp hp3 hv0 hv1 hk hkH hm0 hpoly X Y hX hY hXp hYp hmass
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_physical_upper {p v n m A theta k m0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hk : 0 < k) (hkH : k ≤ curvatureHalfWeight p v) (hm0 : 0 < m0)
    (hpoly : (curvatureUpperAlpha p v) ^ 2 ≤
      4 * k * (curvatureHalfWeight p v - k) * ((p - 1) / 2) ^ 2 * m0)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i) ^ p)
    : ∃ f : ℝ,
      (A * k / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_variance_upper hp hp3 hv0 hv1 hk hkH hm0 hpoly X Y hX hY hXp hYp hmass
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_physical_fallback_lower {p v n m A theta : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 4 : ℝ) ≤ v) (hv1 : v ≤ 1 / 2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hk : 0 ≤ (curvatureHalfWeight p v - curvatureLowerAlpha p v))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    : ∃ f : ℝ,
      (A * (curvatureHalfWeight p v - curvatureLowerAlpha p v) / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_fallback_lower hp hp3 hv0 hv1 hk X Y hX hY hXp hYp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem skewSupport_physical_fallback_upper {p v n m A theta y0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3)
    (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v < 1)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (hy0 : 0 < y0)
    (hk : 0 ≤ (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1)))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hY : ∀ i, y0 ≤ Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    : ∃ f : ℝ,
      (A * (curvatureHalfWeight p v - curvatureUpperAlpha p v * (1 / y0 - 1)) / n) *
        (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  apply physical_projected_lift hp hn hm hA hratio X Y hXp hYp
  exact skewSupport_projected_fallback_upper hp hp3 hv0 hv1 hy0 hk X Y hX hY hXp hYp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- A lower square-root enclosure gives the original upper quadratic root. -/
private theorem curvature_root_choice {H alpha g m L : ℝ}
    (hH : 0 < H) (hg : 0 < g) (hm : 0 < m) (hL : 0 ≤ L)
    (hdisc : L ^ 2 ≤ H ^ 2 - alpha ^ 2 / (m * g ^ 2)) :
    let k := (H + L) / 2
    0 < k ∧ k ≤ H ∧ alpha ^ 2 ≤ 4 * k * (H - k) * g ^ 2 * m := by
  have hP : 0 < m * g ^ 2 := by positivity
  have hquot : 0 ≤ alpha ^ 2 / (m * g ^ 2) := div_nonneg (sq_nonneg _) hP.le
  have hLH : L ≤ H := by nlinarith only [hdisc, hquot, hL, hH]
  have hdiv : alpha ^ 2 / (m * g ^ 2) ≤ H ^ 2 - L ^ 2 := by linarith only [hdisc]
  have hbound := (div_le_iff₀ hP).mp hdiv
  dsimp only
  refine ⟨by positivity, by linarith only [hLH], ?_⟩
  convert hbound using 1 <;> first | rfl | ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every original one-sided enclosure preserves the quadratic curvature guard. -/
private theorem curvature_guard_mono {H0 H alpha0 alpha g0 g m0 m k : ℝ}
    (hk : 0 < k) (hkH : k ≤ H0) (hH : H0 ≤ H)
    (ha : 0 ≤ alpha) (ha0 : alpha ≤ alpha0)
    (hg0 : 0 < g0) (hg : g0 ≤ g) (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hguard : alpha0 ^ 2 ≤ 4 * k * (H0 - k) * g0 ^ 2 * m0) :
    k ≤ H ∧ alpha ^ 2 ≤ 4 * k * (H - k) * g ^ 2 * m := by
  have halpha0 : 0 ≤ alpha0 := ha.trans ha0
  have halpha : alpha ^ 2 ≤ alpha0 ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha0) (add_nonneg halpha0 ha)]
  have hg2 : g0 ^ 2 ≤ g ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg) (by linarith : 0 ≤ g + g0)]
  have hbase : 0 ≤ 4 * k * (H0 - k) := by positivity
  have hbase' : 0 ≤ 4 * k * (H - k) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (hkH.trans hH)
  have hstep : 4 * k * (H0 - k) ≤ 4 * k * (H - k) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hH k) (by positivity)
  refine ⟨hkH.trans hH, halpha.trans (hguard.trans ?_)⟩
  calc
    _ ≤ 4 * k * (H - k) * g0 ^ 2 * m0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep (sq_nonneg _)) hm0.le
    _ ≤ 4 * k * (H - k) * g ^ 2 * m0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg2 hbase') hm0.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg hbase' (sq_nonneg _))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem physical_selection_weaken {p n A k K E : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hK : K ≤ k)
    (X Y : Fin 3 → ℝ) (hY : ∀ i, 0 ≤ Y i)
    (hbound : ∃ f : ℝ, (A * k / n) *
      (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤ E) :
    ∃ f : ℝ, (A * K / n) *
      (∑ i, (Y i) ^ (p - 2) * (n * (X i - Y i) - f * Y i) ^ 2) ≤ E := by
  obtain ⟨f, hf⟩ := hbound
  refine ⟨f, le_trans ?_ hf⟩
  apply mul_le_mul_of_nonneg_right
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK hA) hn.le
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hY i) _) (sq_nonneg _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The checked lower-branch selector pays an actual physical estimate at the chosen length. -/
private theorem skewSupport_physical_selected_lower {p v n m A theta H0 alpha0 g0 m0 L : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1/4 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v*n = theta*m)
    (hH0 : 0 < H0) (hH : H0 ≤ curvatureHalfWeight p v)
    (halpha : curvatureLowerAlpha p v ≤ alpha0)
    (hg0 : 0 < g0) (hg : g0 ≤ (p-1)/p) (hm0 : 0 < m0) (hL : 0 ≤ L)
    (hdisc : L^2 ≤ H0^2 - alpha0^2/(m0*g0^2))
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i)^p) :
    ∃ f : ℝ, (A * max (H0-alpha0) ((H0+L)/2) / n) *
      (∑ i, (Y i)^(p-2) * (n*(X i-Y i)-f*Y i)^2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have ha : 0 ≤ curvatureLowerAlpha p v := by
    have h1 : 0 ≤ p-1 := by linarith
    have h2 : 0 ≤ p-2 := by linarith
    have h3 : 0 ≤ 1-2*v := by linarith
    have h4 : 0 ≤ 3-p := by linarith
    unfold curvatureLowerAlpha
    positivity
  obtain ⟨hkr, hkrH, hkrpoly⟩ := curvature_root_choice hH0 hg0 hm0 hL hdisc
  obtain ⟨hkH, hkpoly⟩ := curvature_guard_mono hkr hkrH hH ha halpha hg0 hg hm0 le_rfl hkrpoly
  by_cases hc : H0-alpha0 ≤ (H0+L)/2
  · rw [max_eq_right hc]
    exact skewSupport_physical_lower hp hp3 hv0 hv1 hn hm hA hratio hkr hkH hm0 hkpoly
      X Y hX hY hXp hYp hmass
  · have hkr0 : 0 < (H0+L)/2 := hkr
    have hcf : H0-alpha0 ≤ curvatureHalfWeight p v - curvatureLowerAlpha p v := by linarith
    have hcf0 : 0 ≤ curvatureHalfWeight p v - curvatureLowerAlpha p v := by linarith
    rw [max_eq_left (le_of_not_ge hc)]
    exact physical_selection_weaken hn hA hcf X Y (fun i => (hY i).le)
      (skewSupport_physical_fallback_lower hp hp3 hv0 hv1 hn hm hA hratio hcf0 X Y hX hY hXp hYp)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The upper-branch fallback uses the same original lower coordinate and root selector. -/
private theorem skewSupport_physical_selected_upper {p v n m A theta H0 alpha0 g0 m0 L y0 : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hv0 : (1/2 : ℝ) ≤ v) (hv1 : v < 1)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v*n = theta*m)
    (hH0 : 0 < H0) (hH : H0 ≤ curvatureHalfWeight p v)
    (halpha : curvatureUpperAlpha p v ≤ alpha0)
    (hg0 : 0 < g0) (hg : g0 ≤ (p-1)/2) (hm0 : 0 < m0) (hL : 0 ≤ L)
    (hdisc : L^2 ≤ H0^2 - alpha0^2/(m0*g0^2)) (hy0 : 0 < y0) (hy1 : y0 ≤ 1)
    (X Y : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, y0 ≤ Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hmass : ∀ i, m0 ≤ (Y i)^p) :
    ∃ f : ℝ, (A * max (H0-alpha0*(1/y0-1)) ((H0+L)/2) / n) *
      (∑ i, (Y i)^(p-2) * (n*(X i-Y i)-f*Y i)^2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have hYP (i : Fin 3) : 0 < Y i := hy0.trans_le (hY i)
  have ha : 0 ≤ curvatureUpperAlpha p v := by
    have h1 : 0 ≤ p-1 := by linarith
    have h2 : 0 ≤ p-2 := by linarith
    have h3 : 0 ≤ 2*v-1 := by linarith
    unfold curvatureUpperAlpha
    positivity
  obtain ⟨hkr, hkrH, hkrpoly⟩ := curvature_root_choice hH0 hg0 hm0 hL hdisc
  obtain ⟨hkH, hkpoly⟩ := curvature_guard_mono hkr hkrH hH ha halpha hg0 hg hm0 le_rfl hkrpoly
  by_cases hc : H0-alpha0*(1/y0-1) ≤ (H0+L)/2
  · rw [max_eq_right hc]
    exact skewSupport_physical_upper hp hp3 hv0 hv1 hn hm hA hratio hkr hkH hm0 hkpoly
      X Y hX hYP hXp hYp hmass
  · have hkr0 : 0 < (H0+L)/2 := hkr
    have hcut : 0 ≤ 1/y0-1 := sub_nonneg.mpr ((one_le_div hy0).mpr hy1)
    have hmul := mul_le_mul_of_nonneg_right halpha hcut
    have hcf : H0-alpha0*(1/y0-1) ≤
        curvatureHalfWeight p v - curvatureUpperAlpha p v*(1/y0-1) := by linarith
    have hcf0 : 0 ≤ curvatureHalfWeight p v - curvatureUpperAlpha p v*(1/y0-1) := by linarith
    rw [max_eq_left (le_of_not_ge hc)]
    exact physical_selection_weaken hn hA hcf X Y (fun i => (hYP i).le)
      (skewSupport_physical_fallback_upper hp hp3 hv0 hv1 hn hm hA hratio hy0 hcf0 X Y hX hY hXp hYp)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private structure UpperScalars (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) : Prop where
  v_lower : (1/2 : ℝ) ≤ (thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)
  v_upper : (thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50) < 1
  H_pos : 0 < lo B 157
  H_lower : lo B 157 ≤ curvatureHalfWeight p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50))
  alpha_upper : curvatureUpperAlpha p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) ≤ hi B 183
  g_pos : 0 < lo B 193
  g_lower : lo B 193 ≤ (p-1)/2
  mass_pos : 0 < lo B 134
  mass_lower : lo B 134 ≤ (normalizedModel p tau mu).d^p
  y_pos : 0 < lo B 47
  y_lower : lo B 47 ≤ (normalizedModel p tau mu).d
  y_upper : lo B 47 ≤ 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_upper_scalars {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu) :
    UpperScalars (actualBounds nodes) thetaQ p tau mu := by
  let B := actualBounds nodes
  have hv := bound_128 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 128 < 503)] at hv
  have hhalf' : (1/2 : ℝ) ≤ lo B 128 := by
    rw [half0_model] at hhalf
    exact sub_nonneg.mp hhalf
  have hV := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨7,142⟩ (hrequired _ (by simp)) (by decide : 142 < 503)
  change 0 < v142 B thetaQ p tau mu at hV
  have hV' : 0 < 1 - ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50)) := by
    simpa only [v142, v140, v139, v141, model_128, Rat.cast_one, sub_eq_add_neg] using hV
  have hH := bound_157 thetaQ p tau mu hinputs hcheck hshape
  have ha := bound_183 thetaQ p tau mu hinputs hcheck hshape
  have hg := bound_193 thetaQ p tau mu hinputs hcheck hshape
  have hm := bound_134 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 157 < 503)] at hH
  rw [boundsAt_take nodes (by decide : 183 < 503)] at ha
  rw [boundsAt_take nodes (by decide : 193 < 503)] at hg
  rw [boundsAt_take nodes (by decide : 134 < 503)] at hm
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hy := contains_at hr 47 (by change 47 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 47) (EndpointNormalizedModel541.v47 p tau mu) at hy
  rw [boundsAt_take nodes (by decide : 47 < 503), base_47] at hy
  have hy1 := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨9,206⟩ (hrequired _ (by simp)) (by decide : 206 < 503)
  change 0 ≤ v206 B thetaQ p tau mu at hy1
  have hy1' : (normalizedModel p tau mu).d ≤ 1 := by
    have hh : 0 ≤ 1 - (normalizedModel p tau mu).d := by
      simpa only [v206, v205, v204, v203, base_47, Rat.cast_one, sub_eq_add_neg] using hy1
    linarith only [hh]
  refine ⟨hhalf'.trans hv.1, by linarith only [hV'], ?_, ?_, ?_, ?_, hg.1, ?_, hm.1, ?_, hy.1, hy.1.trans hy1'⟩
  · exact projected_guard_lower hcheck 0 157 (hrequired _ (by simp))
  · exact hH.1
  · exact ha.2
  · exact projected_guard_lower hcheck 2 193 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 4 134 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 8 47 (hrequired _ (by simp))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private structure LowerScalars (B : Fin 503 → RatBounds) (p v mass : ℝ)
    (Hidx aidx gidx midx : Fin 503) : Prop where
  v_lower : (1/4 : ℝ) ≤ v
  v_upper : v ≤ 1/2
  H_pos : 0 < lo B Hidx
  H_lower : lo B Hidx ≤ curvatureHalfWeight p v
  alpha_upper : curvatureLowerAlpha p v ≤ hi B aidx
  g_pos : 0 < lo B gidx
  g_lower : lo B gidx ≤ (p-1)/p
  mass_pos : 0 < lo B midx
  mass_lower : lo B midx ≤ mass
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_lower_scalars1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu) :
    LowerScalars (actualBounds nodes) p ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar) ((normalizedModel p tau mu).d^p) 278 326 334 255 := by
  let B := actualBounds nodes
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hv := bound_249 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 249 < 503)] at hv
  have hhalf' : hi B 249 ≤ (1/2 : ℝ) := by
    rw [half1_model] at hhalf
    exact sub_nonneg.mp hhalf
  have hq := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨6,259⟩ (hrequired _ (by simp)) (by decide : 259 < 503)
  change 0 ≤ v259 B thetaQ p tau mu at hq
  have hq' : (1/4 : ℝ) ≤ (thetaQ : ℝ)*(normalizedModel p tau mu).nStar := by
    norm_num [v259, v258, v257, v256, model_249] at hq
    linarith only [hq]
  have hH := bound_278 thetaQ p tau mu hinputs hcheck hshape
  have ha := bound_326 thetaQ p tau mu hinputs hcheck hshape
  have hg := bound_334 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 278 < 503)] at hH
  rw [boundsAt_take nodes (by decide : 326 < 503)] at ha
  rw [boundsAt_take nodes (by decide : 334 < 503)] at hg
  have hm := bound_255 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 255 < 503)] at hm
  refine ⟨hq', hv.2.trans hhalf', ?_, hH.1, ha.2, ?_, hg.1, ?_, hm.1⟩
  · exact projected_guard_lower hcheck 0 278 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 2 334 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 4 255 (hrequired _ (by simp))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_lower_scalars2 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu) :
    LowerScalars (actualBounds nodes) p ((thetaQ : ℝ)) ((1/3 : ℝ)) 403 451 459 380 := by
  let B := actualBounds nodes
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hv := contains_at hr 378 (by change 378 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 378) (thetaQ : ℝ) at hv
  rw [boundsAt_take nodes (by decide : 378 < 503)] at hv
  have hhalf' : hi B 378 ≤ (1/2 : ℝ) := by
    rw [half2_model] at hhalf
    exact sub_nonneg.mp hhalf
  have hq := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨6,384⟩ (hrequired _ (by simp)) (by decide : 384 < 503)
  change 0 ≤ v384 B thetaQ p tau mu at hq
  have hq' : (1/4 : ℝ) ≤ (thetaQ : ℝ) := by
    norm_num [v384, v383, v382, v381, v378, v103] at hq
    linarith only [hq]
  have hH := bound_403 thetaQ p tau mu hinputs hcheck hshape
  have ha := bound_451 thetaQ p tau mu hinputs hcheck hshape
  have hg := bound_459 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 403 < 503)] at hH
  rw [boundsAt_take nodes (by decide : 451 < 503)] at ha
  rw [boundsAt_take nodes (by decide : 459 < 503)] at hg
  have hm := contains_at hr 380 (by change 380 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 380) (v380 B thetaQ p tau mu) at hm
  rw [boundsAt_take nodes (by decide : 380 < 503)] at hm
  norm_num only [v380, v379, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hm
  refine ⟨hq', hv.2.trans hhalf', ?_, hH.1, ha.2, ?_, hg.1, ?_, hm.1⟩
  · exact projected_guard_lower hcheck 0 403 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 2 459 (hrequired _ (by simp))
  · exact projected_guard_lower hcheck 4 380 (hrequired _ (by simp))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem reference_input_length_pos {p tau mu : ℝ} (ht0 : 0 < tau) (ht1 : tau ≤ 1) :
    0 < (normalizedModel p tau mu).nStar := by
  change 0 < (3 : ℝ)^(-1/p) / ((2-tau)*(2+tau^p)^(-1/p))
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (mul_pos (by linarith only [ht1]) (Real.rpow_pos_of_pos (by positivity) _))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_physical_input0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (i : Fin 3) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, ((2-mu)*selected0 B/(19/50 : ℝ)) *
      (∑ m, (Y m)^(p-2)*((19/50 : ℝ)*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p ((19/50 : ℝ) • X) ((normalizedModel p tau mu).nStar • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) ((19/50 : ℝ) • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  have hY := positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht1 i
  have hmstar := reference_input_length_pos (p := p) (mu := mu) ht0 ht1
  have hA : 0 ≤ 2-mu := by linarith only [hmu]
  have hs := original_upper_scalars thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
  have hr := original_root0 thetaQ p tau mu hinputs hcheck hshape
  have hratio : ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50))*(19/50) =
      (thetaQ : ℝ)*(normalizedModel p tau mu).nStar := by ring
  have hbound := skewSupport_physical_selected_upper hp hp3 hs.v_lower hs.v_upper
    (by norm_num : (0 : ℝ) < 19/50) hmstar hA hratio hs.H_pos hs.H_lower hs.alpha_upper
    hs.g_pos hs.g_lower hs.mass_pos hr.1 hr.2 hs.y_pos hs.y_upper X Y hX
    (fun m => hs.y_lower.trans (hY.2.2.1 m)) hXp hY.2.1
    (fun m => hs.mass_lower.trans (hY.2.2.2 m))
  simpa only [selected0] using hbound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_physical_input1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (i : Fin 3) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, ((2-mu)*selected1 B/(1 : ℝ)) *
      (∑ m, (Y m)^(p-2)*((1 : ℝ)*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p ((1 : ℝ) • X) ((normalizedModel p tau mu).nStar • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) ((1 : ℝ) • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  have hY := positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht1 i
  have hmstar := reference_input_length_pos (p := p) (mu := mu) ht0 ht1
  have hA : 0 ≤ 2-mu := by linarith only [hmu]
  have hs := original_lower_scalars1 thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
  have hr := original_root1 thetaQ p tau mu hinputs hcheck hshape
  have hratio : ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar)*1 =
      (thetaQ : ℝ)*(normalizedModel p tau mu).nStar := mul_one _
  have hbound := skewSupport_physical_selected_lower hp hp3 hs.v_lower hs.v_upper
    (by norm_num : (0 : ℝ) < 1) hmstar hA hratio hs.H_pos hs.H_lower hs.alpha_upper
    hs.g_pos hs.g_lower hs.mass_pos hr.1 hr.2 X Y hX hY.1 hXp hY.2.1
    (fun m => hs.mass_lower.trans (hY.2.2.2 m))
  simpa only [selected1] using hbound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_physical_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) :
    let B := actualBounds nodes
    let Y := fun _m : Fin 3 => (normalizedModel p tau mu).a
    ∃ f : ℝ, (mu*selected2 B/1) * (∑ m, (Y m)^(p-2)*(1*(X m-Y m)-f*Y m)^2) ≤
      mu*(normSupportDefect p ((1 : ℝ) • X) ((1 : ℝ) • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((1 : ℝ) • Y) ((1 : ℝ) • X)) := by
  let B := actualBounds nodes
  let Y := fun _m : Fin 3 => (normalizedModel p tau mu).a
  have hY := totalReferenceUnit_data (by linarith only [hp] : 0 < p)
  have hs := original_lower_scalars2 thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
  have hr := original_root2 thetaQ p tau mu hinputs hcheck hshape
  have hratio : (thetaQ : ℝ)*1 = (thetaQ : ℝ)*1 := rfl
  have hbound := skewSupport_physical_selected_lower hp hp3 hs.v_lower hs.v_upper
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hmu hratio
    hs.H_pos hs.H_lower hs.alpha_upper hs.g_pos hs.g_lower hs.mass_pos hr.1 hr.2 X Y hX
    (fun _m => hY.1) hXp hY.2.2 (fun _m => hs.mass_lower.trans_eq hY.2.1.symm)
  simpa only [selected2] using hbound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private noncomputable def projectedDiagonal (B : Fin 503 → RatBounds) : ℝ := min (lo B 235) (lo B 370)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private noncomputable def projectedOther (B : Fin 503 → RatBounds) : ℝ := min (lo B 242) (lo B 377)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private noncomputable def projectedTotal (B : Fin 503 → RatBounds) : ℝ := lo B 495
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_input_coefficient0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (i m : Fin 3) :
    let B := actualBounds nodes
    (if m=i then projectedDiagonal B else projectedOther B) ≤
      ((2-mu)*selected0 B/(19/50 : ℝ))*(positiveReferenceUnit p tau i m)^(p-2) := by
  let B := actualBounds nodes
  have hd := bound_235 thetaQ p tau mu hinputs hcheck hshape
  have ho := bound_242 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 235 < 503)] at hd
  rw [boundsAt_take nodes (by decide : 242 < 503)] at ho
  by_cases hm : m=i
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_pos hm]
    change min (lo B 235) (lo B 370) ≤ ((2-mu)*selected0 B/(19/50 : ℝ))*(normalizedModel p tau mu).d^(p-2)
    refine (min_le_left _ _).trans (hd.1.trans_eq ?_)
    change ((2-mu)/(19/50 : ℝ))*selected0 B*(normalizedModel p tau mu).d^(p-2) = _
    ring
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_neg hm]
    change min (lo B 242) (lo B 377) ≤ ((2-mu)*selected0 B/(19/50 : ℝ))*(normalizedModel p tau mu).u^(p-2)
    refine (min_le_left _ _).trans (ho.1.trans_eq ?_)
    change ((2-mu)/(19/50 : ℝ))*selected0 B*(normalizedModel p tau mu).u^(p-2) = _
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_input_coefficient1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (i m : Fin 3) :
    let B := actualBounds nodes
    (if m=i then projectedDiagonal B else projectedOther B) ≤
      ((2-mu)*selected1 B/(1 : ℝ))*(positiveReferenceUnit p tau i m)^(p-2) := by
  let B := actualBounds nodes
  have hd := bound_370 thetaQ p tau mu hinputs hcheck hshape
  have ho := bound_377 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 370 < 503)] at hd
  rw [boundsAt_take nodes (by decide : 377 < 503)] at ho
  by_cases hm : m=i
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_pos hm]
    change min (lo B 235) (lo B 370) ≤ ((2-mu)*selected1 B/(1 : ℝ))*(normalizedModel p tau mu).d^(p-2)
    refine (min_le_right _ _).trans (hd.1.trans_eq ?_)
    change (2-mu)*selected1 B*(normalizedModel p tau mu).d^(p-2) = _
    ring
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_neg hm]
    change min (lo B 242) (lo B 377) ≤ ((2-mu)*selected1 B/(1 : ℝ))*(normalizedModel p tau mu).u^(p-2)
    refine (min_le_right _ _).trans (ho.1.trans_eq ?_)
    change (2-mu)*selected1 B*(normalizedModel p tau mu).u^(p-2) = _
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_total_coefficient {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    projectedTotal (actualBounds nodes) ≤ mu*selected2 (actualBounds nodes)*(normalizedModel p tau mu).a^(p-2) := by
  have h := bound_495 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 495 < 503)] at h
  exact h.1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_common_coefficients_positive {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards) :
    0 < projectedDiagonal (actualBounds nodes) ∧ 0 < projectedOther (actualBounds nodes) ∧
      0 < projectedTotal (actualBounds nodes) := by
  have hd := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨22,498⟩ (hrequired _ (by simp)) (by decide : 498 < 503)
  have ho := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨23,501⟩ (hrequired _ (by simp)) (by decide : 501 < 503)
  have hw := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨24,502⟩ (hrequired _ (by simp)) (by decide : 502 < 503)
  change 0 < v498 (actualBounds nodes) thetaQ p tau mu at hd
  change 0 < v501 (actualBounds nodes) thetaQ p tau mu at ho
  change 0 < v502 (actualBounds nodes) thetaQ p tau mu at hw
  rw [model_498] at hd
  rw [model_501] at ho
  rw [model_502] at hw
  exact ⟨hd, ho, hw⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem coordinate_curvature_weaken {p n k E : ℝ} (c X Y : Fin 3 → ℝ)
    (hc : ∀ i, c i ≤ k*(Y i)^(p-2))
    (hb : ∃ f : ℝ, k*(∑ i, (Y i)^(p-2)*(n*(X i-Y i)-f*Y i)^2) ≤ E) :
    ∃ f : ℝ, (∑ i, c i*(n*(X i-Y i)-f*Y i)^2) ≤ E := by
  obtain ⟨f, hf⟩ := hb
  refine ⟨f, le_trans ?_ hf⟩
  calc
    _ ≤ ∑ i, k*(Y i)^(p-2)*(n*(X i-Y i)-f*Y i)^2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_uniform_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (i : Fin 3)
    {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, (∑ m, (if m=i then projectedDiagonal B else projectedOther B)*
      (n*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • X) ((normalizedModel p tau mu).nStar • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) (n • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  let c := fun m : Fin 3 => if m=i then projectedDiagonal B else projectedOther B
  have hpos := original_common_coefficients_positive thetaQ p tau mu hinputs hcheck hshape hrequiredC
  have hc (m : Fin 3) : 0 < c m := by
    dsimp only [c]
    split_ifs
    · exact hpos.1
    · exact hpos.2.1
  have hY := positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht1 i
  have hmstar : 0 < (normalizedModel p tau mu).nStar := by
    change 0 < (3 : ℝ)^(-1/p) / ((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht1]) (Real.rpow_pos_of_pos (by positivity) _))
  have hleft := coordinate_curvature_weaken c X Y
    (fun m => original_input_coefficient0 thetaQ p tau mu hinputs hcheck hshape i m)
    (original_physical_input0 thetaQ p tau mu hinputs hcheck hshape hrequired0 hhalf0
      hp hp3 ht0 ht1 hmu X hX hXp i)
  have hright := coordinate_curvature_weaken c X Y
    (fun m => original_input_coefficient1 thetaQ p tau mu hinputs hcheck hshape i m)
    (original_physical_input1 thetaQ p tau mu hinputs hcheck hshape hrequired1 hhalf1
      hp hp3 ht0 ht1 hmu X hX hXp i)
  exact physical_curvature_length_transfer hp (by norm_num : (0 : ℝ) < 19/50) hn0 hn1
    hmstar c X Y hc hY.1 hXp hY.2.1 hleft hright
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_uniform_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) :
    ∃ gamma : ℝ, projectedTotal (actualBounds nodes)*
      (∑ m, (X m-(normalizedModel p tau mu).a-gamma)^2) ≤
      mu*(normSupportDefect p X (fun _m : Fin 3 => (normalizedModel p tau mu).a) -
        (thetaQ : ℝ)*normSupportDefect p (fun _m : Fin 3 => (normalizedModel p tau mu).a) X) := by
  let B := actualBounds nodes
  let a := (normalizedModel p tau mu).a
  have hc := original_total_coefficient thetaQ p tau mu hinputs hcheck hshape
  have hb := original_physical_total thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
    hp hp3 hmu X hX hXp
  obtain ⟨f, hf⟩ := hb
  refine ⟨f*a, le_trans ?_ (by simpa only [one_smul] using hf)⟩
  calc
    _ = ∑ m : Fin 3, projectedTotal B*(X m-a-f*a)^2 := Finset.mul_sum _ _ _
    _ ≤ ∑ m : Fin 3, (mu*selected2 B*a^(p-2))*(X m-a-f*a)^2 :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (mu*selected2 B/1)*(∑ m : Fin 3, a^(p-2)*(1*(X m-a)-f*a)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _hm
      ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_signed_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (U : Fin 3 → ℝ) (i : Fin 3) (hdiag : U i ≤ 0) (hother : ∀ m, m ≠ i → 0 ≤ U m)
    (hUp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1) {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau mu
    let Y := projectionStar cy.u cy.d i
    ∃ f : ℝ, (∑ m, (if m=i then projectedDiagonal B else projectedOther B)*
      (n*(U m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • U) (cy.nStar • Y) -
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
  obtain ⟨f, hf⟩ := original_uniform_input thetaQ p tau mu hinputs hcheck hshape
    hrequired0 hrequired1 hrequiredC hhalf0 hhalf1 hp hp3 ht0 ht1 hmu V hV hVp i hn0 hn1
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
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_allocation {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hpaid : ProjectedEndpointTemplate.Payments (ProjectedEndpointTemplate.actualBounds nodes) thetaQ Dq p tau)
    (ht0 : 0 < tau) (ht1 : tau ≤ 1) :
    let B := actualBounds nodes
    let F := ProjectedEndpointTemplate.actualBounds nodes
    1/projectedDiagonal B + tau^2/(2*projectedOther B) ≤ (Dq : ℝ) ∧
      (1+2*(normalizedModel p tau mu).r)^2/(Dq : ℝ)+ProjectedEndpointTemplate.fixedM F Dq ≤
        2*projectedOther B ∧
      projectionCoefficient (Dq : ℝ) (ProjectedEndpointTemplate.fixedM F Dq) (projectedTotal B) =
        ProjectedEndpointTemplate.fixedZ F Dq := by
  let B := actualBounds nodes
  let F := ProjectedEndpointTemplate.actualBounds nodes
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have ht := contains_at hr 1 (by change 1 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 1) tau at ht
  rw [boundsAt_take nodes (by decide : 1 < 503)] at ht
  have hh := contains_at hr 74 (by change 74 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 74) (EndpointNormalizedModel541.v74 p tau mu) at hh
  have hh74 : EndpointNormalizedModel541.v74 p tau mu = (normalizedModel p tau mu).h := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.h (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [boundsAt_take nodes (by decide : 74 < 503), hh74] at hh
  have ht2 : tau^2 ≤ ((boundsAt nodes 1).hi : ℝ)^2 := pow_le_pow_left₀ ht0.le ht.2 2
  have hh0 : 0 ≤ (normalizedModel p tau mu).h := by
    change 0 ≤ 1+2*((1-tau)/2)
    linarith only [ht1]
  have hh2 : ((normalizedModel p tau mu).h)^2 ≤ ((boundsAt nodes 74).hi : ℝ)^2 :=
    pow_le_pow_left₀ hh0 hh.2 2
  have htdiv := div_le_div_of_nonneg_right ht2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpaid.co_pos.le)
  have hhdiv := div_le_div_of_nonneg_right hh2 hpaid.D_pos.le
  have hadd := add_le_add (le_refl (1/projectedDiagonal B)) htdiv
  refine ⟨hadd.trans hpaid.D0_le, ?_, rfl⟩
  change (normalizedModel p tau mu).h^2/(Dq : ℝ)+
    (2*ProjectedEndpointTemplate.co F-(ProjectedEndpointTemplate.hi F 74)^2/(Dq : ℝ)) ≤
      2*ProjectedEndpointTemplate.co F
  change (normalizedModel p tau mu).h^2/(Dq : ℝ) ≤
    (ProjectedEndpointTemplate.hi F 74)^2/(Dq : ℝ) at hhdiv
  linarith only [hhdiv]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem actual_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun m => v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
private theorem original_input_energy {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequired2 : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hhalf2 : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu)
    (hpaid : ProjectedEndpointTemplate.Payments (ProjectedEndpointTemplate.actualBounds nodes) thetaQ Dq p tau)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (1/2 : ℝ) 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) :
    let cy := normalizedModel p tau mu
    let Y := cyclicReference p tau
    ProjectedEndpointTemplate.fixedZ (ProjectedEndpointTemplate.actualBounds nodes) Dq *
      (∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2 +
        (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤
      (2-mu)*(∑ i, (normSupportDefect p (X.inputs i) (Y i) -
        (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))) +
      mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
        (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs)) := by
  let B := actualBounds nodes
  let F := ProjectedEndpointTemplate.actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := cyclicReference p tau
  let n := fun i => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)
  let inputEnergy := fun i => (2-mu)*(normSupportDefect p (X.inputs i) (Y i) -
    (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))
  let totalEnergy := mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
    (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs))
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht2 : tau < 2 := by linarith only [ht.2]
  have hrow (i : Fin 3) : ∃ f : ℝ,
      let e := fun m => projectionInputError X.inputs n cy.u cy.d i m - f*projectionStar cy.u cy.d i m
      projectedDiagonal B*(e i)^2 + projectedOther B*((e (projectionNext i))^2+(e (projectionPrev i))^2) ≤
        inputEnergy i := by
    let U := fun m => X.inputs i m/n i
    have hUp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1 := actual_normalized_unit hp0 _ (X.input_pos i)
    have hUd : U i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) (X.input_pos i).le
    have hUo (m : Fin 3) (hm : m ≠ i) : 0 ≤ U m :=
      div_nonneg (hother i m hm) (X.input_pos i).le
    obtain ⟨f, hf⟩ := original_signed_input thetaQ p tau mu hinputs hcheck hshape
      hrequired0 hrequired1 hrequiredC hhalf0 hhalf1 hp hp3 ht0 ht.2.le hmu1 U i hUd hUo hUp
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
    change (∑ m, (if m=i then projectedDiagonal B else projectedOther B)*
      (n i*(U m-projectionStar cy.u cy.d i m)-f*projectionStar cy.u cy.d i m)^2) ≤ inputEnergy i at hf
    simp_rw [herr] at hf
    rw [cyclic_coordinate_quadratic] at hf
    exact ⟨f, hf⟩
  have hWp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (stationarityTotal X.inputs) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal X.inputs)
    rw [X.total_one, Real.one_rpow] at hh
    simpa only [_root_.HlawkaSchatten.DiagonalConstruction.powerSum, Real.norm_eq_abs] using hh.symm
  have htotal := original_uniform_total thetaQ p tau mu hinputs hcheck hshape hrequired2 hhalf2
    hp hp3 hmu0 (stationarityTotal X.inputs) hW hWp
  have href := normalized_reference_total (mu := mu) hp ht
  rw [← href] at htotal
  have htotal' : ∃ gamma : ℝ,
      projectedTotal B*(∑ m, (projectionTotalError X.inputs cy.a m-gamma)^2) ≤ totalEnergy := htotal
  have ha := original_allocation thetaQ Dq p tau mu hinputs hcheck hshape hpaid ht0 ht.2.le
  have htau : tau+2*cy.r = 1 := by change tau+2*((1-tau)/2)=1; ring
  have he := projected_physical_energy X.inputs n inputEnergy (a := cy.a) rfl htau
    hpaid.cd_pos hpaid.co_pos hpaid.D_pos hpaid.M_pos hpaid.cw_pos ha.1 ha.2.1 hrow htotal'
  change projectionCoefficient (Dq : ℝ) (ProjectedEndpointTemplate.fixedM F Dq) (projectedTotal B)*
    (∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2 +
      (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤ (∑ i, inputEnergy i)+totalEnergy at he
  rw [ha.2.2] at he
  simpa only [inputEnergy, totalEnergy, ← Finset.mul_sum] using he
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
/-- The original reverse-response Q guard has its actual mathematical formula. -/
private theorem model_606 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v606 B thetaQ Dq p tau mu =
      (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) -
        2 * (normalizedModel p tau 0).r ^ (p - 1) := by
  norm_num [v606, v605, v604, v603, v602, v601, v600, v599, v598, v597,
    v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v503,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_675 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v675 B thetaQ Dq p tau mu = endpointR p tau (3/10) := by
  norm_num [v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.hi, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
set_option maxRecDepth 65536 in
/-- Original guard occurrences pay actual R(Q)>0 and its reverse-response Q guard. -/
private theorem original_q_conditions {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hR : (⟨14,675⟩ : NamedGuard) ∈ guards) (hG : (⟨20,606⟩ : NamedGuard) ∈ guards) :
    0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      2 * (normalizedModel p tau 0).r ^ (p - 1) ≤
        (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) := by
  obtain ⟨ys,heval,hrel,hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys = values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  constructor
  · obtain ⟨x,hx,hpos⟩ := hn ⟨14,675⟩ hR
    change some (v675 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [model_675] at hx
    have he : endpointR p tau (3 / 10) = x := Option.some.inj hx
    have hh : 0 < endpointR p tau (3 / 10) := by
      simpa [← he, guardHolds, (show guardStrict (14 : Fin 43) = true by decide)] using hpos
    simpa only [endpointR_eq_largePairR p tau (3 / 10) (by norm_num)] using hh
  · obtain ⟨x,hx,hpos⟩ := hn ⟨20,606⟩ hG
    change some (v606 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [model_606] at hx
    have he : (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) -
        2 * (normalizedModel p tau 0).r ^ (p - 1) = x := Option.some.inj hx
    have hh : 0 ≤ (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) -
        2 * (normalizedModel p tau 0).r ^ (p - 1) := by
      simpa [← he, guardHolds, (show guardStrict (20 : Fin 43) = false by decide)] using hpos
    exact sub_nonneg.mp hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
/-- The original checked large-pair payment is the actual maximum of the two mathematical endpoint functions. -/
private theorem actual_endpoint_max_paid {B : Fin 830 → RatBounds} {thetaQ Dq : ℚ} {p tau : ℝ}
    (hpaid : Payments B thetaQ Dq p tau) (htau : tau ≤ 1) :
    max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ) ^ (1 / p)) (3 / 10))
      (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ) ^ (1 / p)) (17 / 25)) < fixedGoal B thetaQ Dq := by
  have hh := hpaid.large_strict
  rw [endpointValue_eq_largePairK1 p tau (3 / 10) htau (by norm_num),
    endpointValue_eq_largePairK1 p tau (17 / 25) htau (by norm_num)] at hh
  exact hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame Set
set_option maxRecDepth 65536
private theorem model_538 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v538 B thetaQ Dq p tau mu = (3/10 : ℝ)/largePairB p (3/10) -
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
  norm_num [v538, v537, v536, v535, v534, v533, v532, v531, v530, v529, v528, v527,
    v526, v525, v524, v523, v522, v521, v520, v519, v518, v517, v516, v515, v514,
    v513, v512, v511, v510, v509, v508, v507, v506, v505, v504, v503,
    EndpointNormalizedModel541.v0, base_32, normalizedModel, largePairB,
    div_eq_mul_inv, sub_eq_add_neg]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame Set
set_option maxRecDepth 65536
private theorem original_small_guard {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hG : (⟨13,538⟩ : NamedGuard) ∈ guards) :
    (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10) := by
  obtain ⟨ys, heval, _hrel, hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys = values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  obtain ⟨x, hx, hpos⟩ := hn ⟨13,538⟩ hG
  change some (v538 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
  rw [model_538] at hx
  have he := Option.some.inj hx
  have hh : 0 ≤ (3/10 : ℝ)/largePairB p (3/10)-(2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
    simpa [← he, guardHolds, (show guardStrict (13 : Fin 43) = false by decide)] using hpos
  exact sub_nonneg.mp hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame Set
set_option maxRecDepth 65536
private theorem actual_pair_length_floor {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true)
    (hshape : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true) :
    lo (actualBounds nodes) 68 ≤ (normalizedModel p tau 0).PStar := by
  have hr := ProjectedCoefficientTemplate.projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 68 (by change 68 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 68) (EndpointNormalizedModel541.v68 p tau mu) at hb
  have he : EndpointNormalizedModel541.v68 p tau mu = (normalizedModel p tau mu).PStar := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.PStar (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [ProjectedCoefficientTemplate.boundsAt_take nodes (by decide : 68 < 503), he] at hb
  exact hb.1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame Set
set_option maxRecDepth 65536
private theorem projected_small_coefficient_eq {p tau : ℝ} (hp3 : p ≤ 3) :
    smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10) =
      smallValue p tau := by
  have hp34 : p ≤ (17/5 : ℝ) := by linarith only [hp3]
  simp only [smallPairCoefficient, smallValue, if_pos hp34, if_pos hp3, one_mul, largePairB]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame Set
set_option maxRecDepth 65536
private theorem actual_scalar_payments {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true)
    (hshape : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (1/2 : ℝ) 1) (htheta : 0 < (thetaQ : ℝ)) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau 0
    smallPairCoefficient p cy.r cy.C (3/10)/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq ∧
      max (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (3/10))
        (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (17/25))/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau 0
  have hM : 0 < cy.PStar := by
    rw [normalized_reference_pair_length hp ht]
    exact (cyclicReference_norms hp ht).2.2.1
  have hf := actual_pair_length_floor thetaQ p tau mu hinputs hcheck hshape
  have hZ : 0 < fixedZ B Dq := hpaid.Z_pos
  have hmul := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4*(thetaQ : ℝ)*fixedZ B Dq)
  change 4*(thetaQ : ℝ)*fixedZ B Dq*lo B 68 ≤
    4*(thetaQ : ℝ)*fixedZ B Dq*cy.PStar at hmul
  have hgoal : fixedGoal B thetaQ Dq ≤ 4*(thetaQ : ℝ)*cy.PStar*fixedZ B Dq := by
    dsimp only [fixedGoal]
    nlinarith only [hmul]
  have hs := hpaid.small_strict.le.trans hgoal
  have hl := (actual_endpoint_max_paid hpaid ht.2.le).le.trans hgoal
  constructor
  · rw [projected_small_coefficient_eq hp3]
    apply (div_le_iff₀ hM).mpr
    nlinarith only [hs]
  · apply (div_le_iff₀ hM).mpr
    nlinarith only [hl]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate Set
set_option maxRecDepth 65536
private theorem original_unit_pair_product {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true)
    (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hproj : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hsmall : (⟨13,538⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,675⟩ : NamedGuard) ∈ guards) (hG : (⟨20,606⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp : (27/10 : ℝ) ≤ p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (htheta : 0 < (thetaQ : ℝ)) (n : ℝ) (hn : 0 < n)
    (v : Fin 3 → ℝ) (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0) (hTV : pairOffNorm p v ≤ 17/25) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau 0
    normSupportDefect p (n • v) (cy.PStar • largePairReference cy.r cy.C)^2 ≤
      (4*(thetaQ : ℝ)*fixedZ B Dq)*
      normSupportDefect p (cy.PStar • largePairReference cy.r cy.C) (n • v)*
        ((n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau 0
  have hp2 : 2 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hpU : p ≤ (17/4 : ℝ) := by linarith only [hp3]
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
  have hpay := actual_scalar_payments thetaQ Dq p tau mu hinputs hcheck hproj hpaid hp2 hp3 htHalf htheta
  have hvnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v = 1 := by change _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v^(1/p)=1; rw [hv, Real.one_rpow]
  have hrnorm := largePairReference_norm hp0 hr.le (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl)
  have hnV : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (n • v) := by rw [lpNorm_smul hp0, hvnorm, abs_of_pos hn, mul_one]; exact hn
  have hmY : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cy.PStar • largePairReference cy.r cy.C) := by
    rw [lpNorm_smul hp0, hrnorm, abs_of_pos hm, mul_one]
    exact hm
  have hreverse := normSupportDefect_nonneg hp2 (cy.PStar • largePairReference cy.r cy.C) (n • v) hmY hnV
  have hZ : 0 ≤ (n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hT : pairOffNorm p v ≤ (3/10 : ℝ)
  · have hg := original_small_guard thetaQ Dq p tau mu hinputs hcheck hshape hsmall
    have hs := normSupportDefect_unit_small_pair_sq_le hp2 hpU
      (by norm_num : (0 : ℝ) < 3/10) (by norm_num : (3/10 : ℝ) < 1) hr.le hC hn hm v hv hb hT hg
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.1 hreverse) hZ)
  · have hTQ : (3/10 : ℝ) ≤ pairOffNorm p v := (lt_of_not_ge hT).le
    have hq := original_q_conditions thetaQ Dq p tau mu hinputs hcheck hshape hR hG
    have hguard := EndpointFinal.all_endpoint_guards_sound row hrow hep hr.le hrUpper
    have hs := normSupportDefect_unit_large_pair_sq_le hp hpU hr hrU
      (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl) (le_refl (17/25 : ℝ))
      (by norm_num : (17/25 : ℝ) ≤ 7/10) hq.1 hguard.1 hq.2 hguard.2.le v hv hb hTQ hTV hn hm
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.2 hreverse) hZ)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate Set
set_option maxRecDepth 65536
private theorem actual_pair_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun m => v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate Set
set_option maxRecDepth 65536
private theorem original_actual_pair_product {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true)
    (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hproj : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hsmall : (⟨13,538⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,675⟩ : NamedGuard) ∈ guards) (hG : (⟨20,606⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp : (27/10 : ℝ) ≤ p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (htheta : 0 < (thetaQ : ℝ)) (X : SharpTriple p) (i : Fin 3)
    (hhead : 0 < stationarityPair X.inputs i i)
    (hTV : pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    let cy := normalizedModel p tau 0
    let Y := cyclicReference p tau
    normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i)^2 ≤
      (4*(thetaQ : ℝ)*fixedZ (actualBounds nodes) Dq)*
      normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i)*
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
  have hU : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p U = 1 := actual_pair_normalized_unit hp0 q hP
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
  have hs := original_unit_pair_product thetaQ Dq p tau mu hinputs hcheck hshape hproj hpaid
    hsmall hR hG row hrow hep hrUpper hp hp3 ht htheta P hP v hv hb hTV
  change normSupportDefect p (P • v) (cy.PStar • largePairReference cy.r cy.C)^2 ≤
    (4*(thetaQ : ℝ)*fixedZ (actualBounds nodes) Dq)*
      normSupportDefect p (cy.PStar • largePairReference cy.r cy.C) (P • v)*
        ((P*(v 1-cy.r*v 0))^2+(P*(v 2-cy.r*v 0))^2) at hs
  simpa only [hact, href, cyclicCoordinates_support, he1, he2] using hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
theorem _root_.solution {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hproj : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequired2 : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ ProjectedCoefficientTemplate.v160 (ProjectedCoefficientTemplate.actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ ProjectedCoefficientTemplate.v281 (ProjectedCoefficientTemplate.actualBounds nodes) thetaQ p tau mu)
    (hhalf2 : 0 ≤ ProjectedCoefficientTemplate.v406 (ProjectedCoefficientTemplate.actualBounds nodes) thetaQ p tau mu)
    (hsmall : (⟨13,538⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,675⟩ : NamedGuard) ∈ guards) (hG : (⟨20,606⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp : (27/10 : ℝ) ≤ p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    0 ≤ comparisonForwardCost p mu X (cyclicReference p tau) -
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
  let K := 4*(thetaQ : ℝ)*fixedZ (actualBounds nodes) Dq
  have hp2 : 2 < p := by linarith only [hp]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hreference := cyclicReference_norms hp2 htHalf
  have hB (i : Fin 3) : 0 ≤ B i := by
    have hy : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y i) := by
      rw [hreference.2.2.2.2.2.2 i]
      exact hreference.2.2.1
    exact normSupportDefect_nonneg hp2 _ _ hy (X.pair_pos i)
  have hZ (i : Fin 3) : 0 ≤ Z i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hZ0 : 0 < fixedZ (actualBounds nodes) Dq := hpaid.Z_pos
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hproduct (i : Fin 3) : (A i)^2 ≤ K*B i*Z i :=
    original_actual_pair_product thetaQ Dq p tau mu hinputs hcheck hshape hproj hpaid hsmall hR hG
      row hrow hep hrUpper hp hp3 ht htheta X i (hhead i) (hTV i)
  have henergy : fixedZ (actualBounds nodes) Dq*(∑ i, Z i) ≤ E :=
    ProjectedCoefficientTemplate.original_input_energy thetaQ Dq p tau mu hinputs hcheck hproj
      hrequired0 hrequired1 hrequired2 hrequiredC hhalf0 hhalf1 hhalf2 hpaid
      hp2 hp3 htHalf hmu0 hmu1 X hN hdiag hother hW
  have hc := comparison_energy_coupling A B Z hB hZ hK htheta hproduct (le_refl K) henergy
  have he : comparisonForwardCost p mu X Y - (thetaQ : ℝ)*comparisonReverseCost p mu X Y =
      E-(∑ i, (A i-(thetaQ : ℝ)*B i)) := by
    unfold comparisonForwardCost comparisonReverseCost
    dsimp only [E, A, B]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  exact hc
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
