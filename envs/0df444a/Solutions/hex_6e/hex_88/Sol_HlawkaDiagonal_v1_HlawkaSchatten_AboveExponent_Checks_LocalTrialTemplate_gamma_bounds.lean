-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate.gamma_bounds
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:45:29.981099+00:00
-- url     : https://prove2.me/submissions/a87356d9-396f-4a40-a487-4772475d5159

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_f5.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFrameV2
import Definitions.hex_47.hex_5e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialMathematicsV2
import Definitions.hex_6f.hex_e7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
import Definitions.hex_d4.hex_f5.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialUniformEnclosures
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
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
import Theorems.hex_c0.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_local_values_enclosed
import Theorems.hex_b9.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_boundsAt_take
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at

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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_4 (B : Fin 257 → RatBounds) (P : Parameters) :
    v4 B P = (3:ℝ)^(1/(P.E:ℝ)) := by
  norm_num [v4, v3, v2, v1, v0, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_12 (B : Fin 257 → RatBounds) (P : Parameters) :
    v12 B P = (3:ℝ)^(1/(P.e:ℝ)) := by
  norm_num [v12, v11, v10, v9, v8, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_4 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 4 < mode.size) :
    Contains (boundsAt nodes 4) ((3:ℝ)^(1/(P.E:ℝ))) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 4 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 4 0 =
      v4 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 4 hindex, model_4] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_12 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 12 < mode.size) :
    Contains (boundsAt nodes 12) ((3:ℝ)^(1/(P.e:ℝ))) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 12 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 12 0 =
      v12 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 12 hindex, model_12] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

private theorem gamma_endpoint_bounds {e p E L U : ℝ} (he : 0 < e) (hep : e ≤ p)
    (hpE : p ≤ E) (hL : L ≤ (3 : ℝ) ^ (1/E)) (hU : (3 : ℝ) ^ (1/e) ≤ U) :
    L / 3 ≤ trialGamma p ∧ trialGamma p ≤ U / 3 := by
  have hp : 0 < p := he.trans_le hep
  have hEP : 1/E ≤ 1/p := one_div_le_one_div_of_le hp hpE
  have hpe : 1/p ≤ 1/e := one_div_le_one_div_of_le he hep
  constructor
  · exact div_le_div_of_nonneg_right
      (hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEP)) (by norm_num)
  · exact div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hpe).trans hU) (by norm_num)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph LocalTrialEnclosures NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.solution (mode : Mode) (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck mode nodes P = true)
    {p : ℝ} (he : 0 < (P.e:ℝ)) (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ)) :
    gammaLo (actualBounds nodes) ≤ trialGamma p ∧ trialGamma p ≤ gammaHi (actualBounds nodes) := by
  have h4 := bound_4 mode P hcheck hshape (by cases mode <;> decide)
  have h12 := bound_12 mode P hcheck hshape (by cases mode <;> decide)
  exact gamma_endpoint_bounds he hep hpE h4.1 h12.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
