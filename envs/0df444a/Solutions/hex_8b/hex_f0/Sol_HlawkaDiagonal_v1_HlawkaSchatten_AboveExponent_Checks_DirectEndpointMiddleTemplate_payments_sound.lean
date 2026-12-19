-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.payments_sound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:44:57.030413+00:00
-- url     : https://prove2.me/submissions/a6d989ab-5f08-4efb-8211-1ffc7019a6aa

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_bd.hex_d6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleFrameV3
import Definitions.hex_01.hex_11.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleMathematicsV3
import Definitions.hex_b7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddlePaymentsV3
import Definitions.hex_e7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleTemplate
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_4c.hex_28.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointMathematicsV3
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_db.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_749
import Theorems.hex_2a.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_752
import Theorems.hex_af.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_753
import Theorems.hex_d5.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_endpoint_values_enclosed
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
import Theorems.hex_f2.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_32
import Theorems.hex_de.hex_44.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_46

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_749 (B : Fin 1080 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    DirectCoefficientTemplate.v749 (prefixBounds B) thetaQ p tau mu = cd B := by
  simpa [cd, lo, DirectCoefficientTemplate.lo, prefixBounds] using
    DirectCoefficientTemplate.model_749 (prefixBounds B) thetaQ p tau mu
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_752 (B : Fin 1080 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    DirectCoefficientTemplate.v752 (prefixBounds B) thetaQ p tau mu = co B := by
  simpa [co, lo, DirectCoefficientTemplate.lo, prefixBounds] using
    DirectCoefficientTemplate.model_752 (prefixBounds B) thetaQ p tau mu
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_753 (B : Fin 1080 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    DirectCoefficientTemplate.v753 (prefixBounds B) thetaQ p tau mu = cw B := by
  simpa [cw, lo, DirectCoefficientTemplate.lo, prefixBounds] using
    DirectCoefficientTemplate.model_753 (prefixBounds B) thetaQ p tau mu
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_838 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v838 B thetaQ Dq p tau mu = smallValue p tau := by
  norm_num [v838, v837, v836, v835, v834, v833, v832, v831, v830, v829, v828, v827, v826, v825, v824, v823, v822, v821, v820, v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v801, v800, v799, v798, v797, v796, v795, v794, v793, v792, v791, v790, v786, v785, v784, v783, v782, v781, v780, v779, v778, v777, v776, v775, v774, v773, v772, v771, v770, v769, v768, v767, v766, v765, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_1041 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1041 B thetaQ Dq p tau mu = max (ProjectedEndpointTemplate.endpointValue p tau (3/10)) (ProjectedEndpointTemplate.endpointValue p tau (17/25)) := by
  norm_num [v1041, v1040, v1039, v1038, v1037, v1036, v1035, v1034, v1033, v1032, v1031, v1030, v1029, v1028, v1027, v1026, v1025, v1024, v1023, v1022, v1021, v1020, v1019, v1018, v1017, v1016, v1015, v1014, v1013, v1012, v1011, v1010, v1009, v1008, v1007, v1006, v1005, v1004, v1003, v1002, v1001, v1000, v999, v998, v997, v996, v995, v994, v993, v992, v991, v990, v989, v988, v987, v986, v985, v984, v983, v982, v981, v980, v979, v978, v977, v976, v975, v974, v973, v972, v971, v970, v969, v968, v967, v966, v965, v964, v963, v962, v961, v960, v959, v958, v957, v956, v955, v954, v953, v952, v951, v950, v949, v948, v947, v946, v945, v944, v943, v942, v941, v940, v939, v938, v937, v936, v935, v934, v933, v932, v931, v930, v929, v928, v927, v926, v925, v924, v923, v922, v921, v920, v919, v918, v917, v916, v915, v914, v913, v912, v911, v910, v909, v908, v907, v906, v905, v904, v903, v902, v901, v900, v899, v898, v897, v896, v895, v894, v893, v892, v891, v890, v889, v888, v887, v886, v885, v884, v883, v882, v881, v880, v879, v878, v877, v876, v875, v874, v873, v872, v871, v870, v869, v868, v867, v866, v865, v864, v863, v862, v861, v860, v859, v858, v857, v839, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_1051 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1051 B thetaQ Dq p tau mu = (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B)) := by
  norm_num [v1051, v1050, v1049, v1048, v1047, v1046, v1045, v1044, v1043, v1042, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_1057 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1057 B thetaQ Dq p tau mu = fixedM B Dq := by
  norm_num [v1057, v1056, v1055, v1054, v1053, v1052, v1042, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_1069 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1069 B thetaQ Dq p tau mu = fixedZ B Dq := by
  norm_num [v1069, v1068, v1067, v1066, v1065, v1064, v1063, v1062, v1061, v1060, v1059, v1058, v1057, v1056, v1055, v1054, v1053, v1052, v1042, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_1076 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1076 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 838 := by
  norm_num [v1076, v1075, v1074, v1073, v1072, v1071, v1070, v1069, v1068, v1067, v1066, v1065, v1064, v1063, v1062, v1061, v1060, v1059, v1058, v1057, v1056, v1055, v1054, v1053, v1052, v1042, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_1078 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v1078 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 1041 := by
  norm_num [v1078, v1077, v1074, v1073, v1072, v1071, v1070, v1069, v1068, v1067, v1066, v1065, v1064, v1063, v1062, v1061, v1060, v1059, v1058, v1057, v1056, v1055, v1054, v1053, v1052, v1042, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    model_749, model_752, model_753,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_749 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 749) (cd (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 749 (by change 749 < 1080; decide)
  change Contains (boundsAt nodes 749) (DirectCoefficientTemplate.v749 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_749] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_752 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 752) (co (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 752 (by change 752 < 1080; decide)
  change Contains (boundsAt nodes 752) (DirectCoefficientTemplate.v752 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_752] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_753 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 753) (cw (actualBounds nodes)) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 753 (by change 753 < 1080; decide)
  change Contains (boundsAt nodes 753) (DirectCoefficientTemplate.v753 (prefixBounds (actualBounds nodes)) thetaQ p tau mu) at hb
  rw [model_753] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_838 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 838) (let B := actualBounds nodes; smallValue p tau) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 838 (by change 838 < 1080; decide)
  change Contains (boundsAt nodes 838) (v838 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_838] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_1041 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1041) (let B := actualBounds nodes; max (ProjectedEndpointTemplate.endpointValue p tau (3/10)) (ProjectedEndpointTemplate.endpointValue p tau (17/25))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1041 (by change 1041 < 1080; decide)
  change Contains (boundsAt nodes 1041) (v1041 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1041] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_1051 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1051) (let B := actualBounds nodes; (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1051 (by change 1051 < 1080; decide)
  change Contains (boundsAt nodes 1051) (v1051 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1051] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_1057 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1057) (let B := actualBounds nodes; fixedM B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1057 (by change 1057 < 1080; decide)
  change Contains (boundsAt nodes 1057) (v1057 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1057] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_1069 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1069) (let B := actualBounds nodes; fixedZ B Dq) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1069 (by change 1069 < 1080; decide)
  change Contains (boundsAt nodes 1069) (v1069 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1069] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_1076 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1076) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 838) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1076 (by change 1076 < 1080; decide)
  change Contains (boundsAt nodes 1076) (v1076 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1076] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_1078 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 1078) (let B := actualBounds nodes; fixedGoal B thetaQ Dq-hi B 1041) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 1078 (by change 1078 < 1080; decide)
  change Contains (boundsAt nodes 1078) (v1078 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_1078] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame
theorem _root_.solution {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hfinite : finitePaymentCheck nodes = true) : Payments (actualBounds nodes) thetaQ Dq p tau := by
  have hf := of_decide_eq_true hfinite
  rcases hf with ⟨hcd,hco,hcw,hm,hz,hd,hs,hl⟩
  let B := actualBounds nodes
  have hcdL : (0:ℝ) < ((boundsAt nodes 749).lo:ℝ) := by exact_mod_cast hcd
  have hcdR : 0 < cd B := hcdL.trans_le (bound_749 thetaQ Dq p tau mu hinputs hcheck hshape).1
  have hcoL : (0:ℝ) < ((boundsAt nodes 752).lo:ℝ) := by exact_mod_cast hco
  have hcoR : 0 < co B := hcoL.trans_le (bound_752 thetaQ Dq p tau mu hinputs hcheck hshape).1
  have hcwL : (0:ℝ) < ((boundsAt nodes 753).lo:ℝ) := by exact_mod_cast hcw
  have hcwR : 0 < cw B := hcwL.trans_le (bound_753 thetaQ Dq p tau mu hinputs hcheck hshape).1
  have hmR : (0:ℝ) < ((boundsAt nodes 1057).lo:ℝ) := by exact_mod_cast hm
  have b1057 := bound_1057 thetaQ Dq p tau mu hinputs hcheck hshape
  have hzR : (0:ℝ) < ((boundsAt nodes 1069).lo:ℝ) := by exact_mod_cast hz
  have b1069 := bound_1069 thetaQ Dq p tau mu hinputs hcheck hshape
  have hdR : (0:ℝ) ≤ ((boundsAt nodes 1051).lo:ℝ) := by exact_mod_cast hd
  have b1051 := bound_1051 thetaQ Dq p tau mu hinputs hcheck hshape
  have hsR : (0:ℝ) < ((boundsAt nodes 1076).lo:ℝ) := by exact_mod_cast hs
  have b1076 := bound_1076 thetaQ Dq p tau mu hinputs hcheck hshape
  have hlR : (0:ℝ) < ((boundsAt nodes 1078).lo:ℝ) := by exact_mod_cast hl
  have b1078 := bound_1078 thetaQ Dq p tau mu hinputs hcheck hshape
  have hM : 0 < fixedM B Dq := hmR.trans_le b1057.1
  have hZ : 0 < fixedZ B Dq := hzR.trans_le b1069.1
  have hD : 1/cd B+(hi B 1)^2/(2*co B) ≤ (Dq:ℝ) := by linarith only [hdR, b1051.1]
  have hDpos : 0 < (Dq:ℝ) :=
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr hcdR)
      (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hcoR).le)).trans_le hD
  have hS : hi B 838 < fixedGoal B thetaQ Dq := by linarith only [hsR, b1076.1]
  have hL : hi B 1041 < fixedGoal B thetaQ Dq := by linarith only [hlR, b1078.1]
  have bS := (bound_838 thetaQ Dq p tau mu hinputs hcheck hshape).2
  have bL := (bound_1041 thetaQ Dq p tau mu hinputs hcheck hshape).2
  exact ⟨hcdR,hcoR,hcwR,hM,hZ,hD,hDpos,bS.trans_lt hS,bL.trans_lt hL⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
