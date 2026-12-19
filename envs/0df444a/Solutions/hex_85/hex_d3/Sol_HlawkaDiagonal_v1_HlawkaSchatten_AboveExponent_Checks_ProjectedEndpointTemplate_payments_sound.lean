-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.payments_sound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:43:42.998621+00:00
-- url     : https://prove2.me/submissions/1139dc43-854b-4b92-81fd-dd7e09c7d613

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_ff.hex_86.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientMathematics
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Definitions.hex_6d.hex_cf.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointFrame
import Definitions.hex_4c.hex_28.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointMathematicsV3
import Definitions.hex_04.hex_43.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointPaymentsV2
import Definitions.hex_29.hex_06.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointTemplate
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
import Theorems.hex_f9.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_graphCheck_sound
import Theorems.hex_25.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_GraphWitnessErasure_templateCheck_sound
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
import Theorems.hex_ac.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_model_498
import Theorems.hex_a5.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_model_501
import Theorems.hex_0c.hex_05.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_model_502
import Theorems.hex_f2.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_32
import Theorems.hex_de.hex_44.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_46
import Theorems.hex_21.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_eval_skeleton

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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_588 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v588 B thetaQ Dq p tau mu = smallValue p tau := by
  norm_num [v588, v587, v586, v585, v584, v583, v582, v581, v580, v579, v578, v577, v576, v575, v574, v573, v572, v571, v570, v569, v568, v567, v566, v565, v564, v563, v562, v561, v560, v559, v558, v557, v556, v555, v554, v553, v552, v551, v550, v549, v548, v547, v546, v545, v544, v543, v542, v541, v540, v539, v535, v534, v533, v532, v531, v530, v529, v528, v527, v526, v525, v524, v523, v522, v521, v520, v519, v518, v517, v516, v515, v514, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_791 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v791 B thetaQ Dq p tau mu = max (endpointValue p tau (3/10)) (endpointValue p tau (17/25)) := by
  norm_num [v791, v790, v789, v788, v787, v786, v785, v784, v783, v782, v781, v780, v779, v778, v777, v776, v775, v774, v773, v772, v771, v770, v769, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v755, v754, v753, v752, v751, v750, v749, v748, v747, v746, v745, v744, v743, v742, v741, v740, v739, v738, v737, v736, v735, v734, v733, v732, v731, v730, v729, v728, v727, v726, v725, v724, v723, v722, v721, v720, v719, v718, v717, v716, v715, v714, v713, v712, v711, v710, v709, v708, v707, v706, v705, v704, v703, v702, v701, v700, v699, v698, v697, v696, v695, v694, v693, v692, v691, v690, v689, v688, v687, v686, v685, v684, v683, v682, v681, v680, v679, v678, v677, v676, v675, v674, v673, v672, v671, v670, v669, v668, v667, v666, v665, v664, v663, v662, v661, v660, v659, v658, v657, v656, v655, v654, v653, v652, v651, v650, v649, v648, v647, v646, v645, v644, v643, v642, v641, v640, v639, v638, v637, v636, v635, v634, v633, v632, v631, v630, v629, v628, v627, v626, v625, v624, v623, v622, v621, v620, v619, v618, v617, v616, v615, v614, v613, v612, v611, v610, v609, v608, v607, v589, v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v504, v503, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_801 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v801 B thetaQ Dq p tau mu = (Dq : ℝ)-(1/cd B+(hi B 1)^2/(2*co B)) := by
  norm_num [v801, v800, v799, v798, v797, v796, v795, v794, v793, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_807 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v807 B thetaQ Dq p tau mu = fixedM B Dq := by
  norm_num [v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_819 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v819 B thetaQ Dq p tau mu = fixedZ B Dq := by
  norm_num [v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_826 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v826 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 588 := by
  norm_num [v826, v825, v824, v823, v822, v821, v820, v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_828 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v828 B thetaQ Dq p tau mu = fixedGoal B thetaQ Dq-hi B 791 := by
  norm_num [v828, v827, v824, v823, v822, v821, v820, v819, v818, v817, v816, v815, v814, v813, v812, v811, v810, v809, v808, v807, v806, v805, v804, v803, v802, v792, smallValue, endpointValue, endpointR, endpointDistance, lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds,
    ProjectedCoefficientTemplate.model_498, ProjectedCoefficientTemplate.model_501, ProjectedCoefficientTemplate.model_502,
    ProjectedCoefficientTemplate.lo, ProjectedCoefficientTemplate.v103,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp <;> (first | rfl | exact mul_comm _ _ | simpa only [sub_eq_add_neg, mul_comm, add_comm])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem endpoint_values_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    List.Forall₂ (fun node value => Contains node.bounds value) nodes
      (values (actualBounds nodes) thetaQ Dq p tau mu) := by
  obtain ⟨ys,heval,hrel,_⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys = values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  simpa only [hy] using hrel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_588 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 588) (let B := actualBounds nodes; smallValue p tau) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 588 (by change 588 < 830; decide)
  change Contains (boundsAt nodes 588) (v588 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_588] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_791 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    Contains (boundsAt nodes 791) (let B := actualBounds nodes; max (endpointValue p tau (3/10)) (endpointValue p tau (17/25))) := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 791 (by change 791 < 830; decide)
  change Contains (boundsAt nodes 791) (v791 (actualBounds nodes) thetaQ Dq p tau mu) at hb
  rw [model_791] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph
private def holds (g : Guard) (x : ℝ) : Prop := if g.strict then 0 < x else 0 ≤ x
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph
private theorem lookup {I : List RatBounds} {values : List ℝ}
    (h : List.Forall₂ Contains I values) {i : ℕ} {J : RatBounds} (hi : I[i]? = some J) :
    ∃ x : ℝ, values[i]? = some x ∧ Contains J x := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons A x Is xs hx htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst J
          exact ⟨x, rfl, hx⟩
      | succ n =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨y, hy, hm⟩ := ih hi
          exact ⟨y, by simpa only [List.getElem?_cons_succ] using hy, hm⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph
private theorem check_sound {bounds : List RatBounds} {values : List ℝ}
    (hrel : List.Forall₂ Contains bounds values) {g : Guard} (h : check bounds g = true) :
    ∃ x : ℝ, values[g.node]? = some x ∧ holds g x := by
  cases hi : bounds[g.node]? with
  | none => simp [check, hi] at h
  | some I =>
      obtain ⟨x, hx, hmem⟩ := lookup hrel hi
      refine ⟨x, hx, ?_⟩
      cases hb : g.strict with
      | false =>
          simp only [check, hi, hb, Bool.false_eq_true, ite_false] at h
          have hs : (0 : ℚ) ≤ I.lo := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
          have hz : 0 ≤ x := (show (0 : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast hs).trans hmem.1
          simpa only [holds, hb, Bool.false_eq_true, ite_false] using hz
      | true =>
          simp only [check, hi, hb, ite_true] at h
          have hs : (0 : ℚ) < I.lo := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
          have hz : 0 < x := (show (0 : ℝ) < (I.lo : ℝ) by exact_mod_cast hs).trans_le hmem.1
          simpa only [holds, hb, ite_true] using hz
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bounds_relation {nodes : List Node} {ys : List ℝ}
    (h : List.Forall₂ (fun node y => Contains node.bounds y) nodes ys) :
    List.Forall₂ Contains (nodes.map Node.bounds) ys := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hm ht ih => exact List.Forall₂.cons hm ih
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.solution {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hcd : (⟨22,498⟩ : NamedGuard) ∈ guards) (hco : (⟨23,501⟩ : NamedGuard) ∈ guards)
    (hcw : (⟨24,502⟩ : NamedGuard) ∈ guards) (hM : (⟨36,807⟩ : NamedGuard) ∈ guards)
    (hZ : (⟨37,819⟩ : NamedGuard) ∈ guards) (hS : (⟨39,826⟩ : NamedGuard) ∈ guards)
    (hL : (⟨38,828⟩ : NamedGuard) ∈ guards)
    (hD : ExtraGraphGuards.check (nodes.map Node.bounds) ⟨false,801⟩ = true) :
    Payments (actualBounds nodes) thetaQ Dq p tau := by
  let B := actualBounds nodes
  obtain ⟨ys,heval,hrel,hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values B thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton B thetaQ Dq p tau mu)
  have hy : ys = values B thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  have hcdpos : 0 < cd B := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨22,498⟩ hcd
    change some (ProjectedCoefficientTemplate.v498 (prefixBounds B) thetaQ p tau mu) = some x at hx
    rw [ProjectedCoefficientTemplate.model_498] at hx
    have he : cd B = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (22 : Fin 43) = true by decide)] using hpos
  have hcopos : 0 < co B := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨23,501⟩ hco
    change some (ProjectedCoefficientTemplate.v501 (prefixBounds B) thetaQ p tau mu) = some x at hx
    rw [ProjectedCoefficientTemplate.model_501] at hx
    have he : co B = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (23 : Fin 43) = true by decide)] using hpos
  have hcwpos : 0 < cw B := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨24,502⟩ hcw
    change some (ProjectedCoefficientTemplate.v502 (prefixBounds B) thetaQ p tau mu) = some x at hx
    rw [ProjectedCoefficientTemplate.model_502] at hx
    have he : cw B = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (24 : Fin 43) = true by decide)] using hpos
  have hmpos : 0 < fixedM B Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨36,807⟩ hM
    change some (v807 B thetaQ Dq p tau mu) = some x at hx
    rw [model_807] at hx
    have he : fixedM B Dq = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (36 : Fin 43) = true by decide)] using hpos
  have hzpos : 0 < fixedZ B Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨37,819⟩ hZ
    change some (v819 B thetaQ Dq p tau mu) = some x at hx
    rw [model_819] at hx
    have he : fixedZ B Dq = x := Option.some.inj hx
    simpa [← he, guardHolds, (show guardStrict (37 : Fin 43) = true by decide)] using hpos
  have hsmall : hi B 588 < fixedGoal B thetaQ Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨39,826⟩ hS
    change some (v826 B thetaQ Dq p tau mu) = some x at hx
    rw [model_826] at hx
    have he : fixedGoal B thetaQ Dq - hi B 588 = x := Option.some.inj hx
    have hh : 0 < fixedGoal B thetaQ Dq - hi B 588 := by
      simpa [← he, guardHolds, (show guardStrict (39 : Fin 43) = true by decide)] using hpos
    linarith only [hh]
  have hlarge : hi B 791 < fixedGoal B thetaQ Dq := by
    obtain ⟨x,hx,hpos⟩ := hn ⟨38,828⟩ hL
    change some (v828 B thetaQ Dq p tau mu) = some x at hx
    rw [model_828] at hx
    have he : fixedGoal B thetaQ Dq - hi B 791 = x := Option.some.inj hx
    have hh : 0 < fixedGoal B thetaQ Dq - hi B 791 := by
      simpa [← he, guardHolds, (show guardStrict (38 : Fin 43) = true by decide)] using hpos
    linarith only [hh]
  have hbr := bounds_relation hrel
  obtain ⟨x,hx,hpos⟩ := ExtraGraphGuards.check_sound hbr hD
  change some (v801 B thetaQ Dq p tau mu) = some x at hx
  rw [model_801] at hx
  have he : (Dq : ℝ) - (1/cd B+(hi B 1)^2/(2*co B)) = x := Option.some.inj hx
  have hd0 : 1/cd B+(hi B 1)^2/(2*co B) ≤ (Dq : ℝ) := by
    have hh : 0 ≤ (Dq : ℝ) - (1/cd B+(hi B 1)^2/(2*co B)) := by
      simpa [← he, ExtraGraphGuards.holds] using hpos
    linarith only [hh]
  have hdpos : 0 < (Dq : ℝ) :=
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr hcdpos)
      (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hcopos).le)).trans_le hd0
  have hs := (bound_588 thetaQ Dq p tau mu hinputs hcheck hshape).2
  have hl := (bound_791 thetaQ Dq p tau mu hinputs hcheck hshape).2
  change smallValue p tau ≤ hi B 588 at hs
  change max (endpointValue p tau (3/10)) (endpointValue p tau (17/25)) ≤ hi B 791 at hl
  exact ⟨hcdpos,hcopos,hcwpos,hmpos,hzpos,hd0,hdpos,hs.trans_lt hsmall,hl.trans_lt hlarge⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
