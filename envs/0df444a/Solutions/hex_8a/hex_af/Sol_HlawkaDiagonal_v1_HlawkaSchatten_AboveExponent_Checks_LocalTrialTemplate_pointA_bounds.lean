-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate.pointA_bounds
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:45:31.211043+00:00
-- url     : https://prove2.me/submissions/d9ab2326-16a3-4c87-8865-2fb332a7d7c0

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_3e.hex_32.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialEnclosuresV2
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
import Theorems.hex_51.hex_15.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialEnclosures_point_endpoint_bounds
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
private theorem model_26 (B : Fin 257 → RatBounds) (P : Parameters) :
    v26 B P = trialNorm 2 1 (P.A:ℝ) (P.E:ℝ) := by
  norm_num [v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_38 (B : Fin 257 → RatBounds) (P : Parameters) :
    v38 B P = trialNorm 2 1 (P.A:ℝ) (P.e:ℝ) := by
  norm_num [v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, v28, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_53 (B : Fin 257 → RatBounds) (P : Parameters) :
    v53 B P = trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.E:ℝ) := by
  norm_num [v53, v52, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v40, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_68 (B : Fin 257 → RatBounds) (P : Parameters) :
    v68 B P = trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.e:ℝ) := by
  norm_num [v68, v67, v66, v65, v64, v63, v62, v61, v60, v59, v58, v57, v56, v55, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_79 (B : Fin 257 → RatBounds) (P : Parameters) :
    v79 B P = ((P.A:ℝ)/hi B 38)^((P.E:ℝ)-1) := by
  norm_num [v79, v78, v77, v76, v75, v74, v73, v72, v71, v70, v39, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_90 (B : Fin 257 → RatBounds) (P : Parameters) :
    v90 B P = ((P.A:ℝ)/lo B 26)^((P.e:ℝ)-1) := by
  norm_num [v90, v89, v88, v87, v86, v85, v84, v83, v82, v81, v27, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_101 (B : Fin 257 → RatBounds) (P : Parameters) :
    v101 B P = (((1-(P.A:ℝ))/2)/hi B 68)^((P.E:ℝ)-1) := by
  norm_num [v101, v100, v99, v98, v97, v96, v95, v94, v93, v92, v69, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_112 (B : Fin 257 → RatBounds) (P : Parameters) :
    v112 B P = (((1-(P.A:ℝ))/2)/lo B 53)^((P.e:ℝ)-1) := by
  norm_num [v112, v111, v110, v109, v108, v107, v106, v105, v104, v103, v54, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_26 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 26 < mode.size) :
    Contains (boundsAt nodes 26) (trialNorm 2 1 (P.A:ℝ) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 26 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 26 0 =
      v26 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 26 hindex, model_26] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_38 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 38 < mode.size) :
    Contains (boundsAt nodes 38) (trialNorm 2 1 (P.A:ℝ) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 38 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 38 0 =
      v38 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 38 hindex, model_38] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_53 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 53 < mode.size) :
    Contains (boundsAt nodes 53) (trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 53 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 53 0 =
      v53 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 53 hindex, model_53] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_68 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 68 < mode.size) :
    Contains (boundsAt nodes 68) (trialNorm 1 2 ((1-(P.A:ℝ))/2) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 68 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 68 0 =
      v68 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 68 hindex, model_68] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_79 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 79 < mode.size) :
    Contains (boundsAt nodes 79) (((P.A:ℝ)/hi (actualBounds nodes) 38)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 79 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 79 0 =
      v79 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 79 hindex, model_79] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_90 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 90 < mode.size) :
    Contains (boundsAt nodes 90) (((P.A:ℝ)/lo (actualBounds nodes) 26)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 90 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 90 0 =
      v90 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 90 hindex, model_90] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_101 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 101 < mode.size) :
    Contains (boundsAt nodes 101) ((((1-(P.A:ℝ))/2)/hi (actualBounds nodes) 68)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 101 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 101 0 =
      v101 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 101 hindex, model_101] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_112 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 112 < mode.size) :
    Contains (boundsAt nodes 112) ((((1-(P.A:ℝ))/2)/lo (actualBounds nodes) 53)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 112 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 112 0 =
      v112 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 112 hindex, model_112] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph LocalTrialEnclosures NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.solution (mode : Mode) (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck mode nodes P = true)
    {p : ℝ} (he : 1 ≤ (P.e:ℝ)) (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (ht0 : 0 ≤ (P.A:ℝ)) (ht1 : (P.A:ℝ) ≤ 1)
    (hML0 : 0 < lo (actualBounds nodes) 26) (hNL0 : 0 < lo (actualBounds nodes) 53) :
    (lo (actualBounds nodes) 26 ≤ trialM (P.A:ℝ) p ∧ trialM (P.A:ℝ) p ≤ hi (actualBounds nodes) 38) ∧
    (lo (actualBounds nodes) 53 ≤ trialN (P.A:ℝ) p ∧ trialN (P.A:ℝ) p ≤ hi (actualBounds nodes) 68) ∧
    (lo (actualBounds nodes) 79 ≤ trialX (P.A:ℝ) p ∧ trialX (P.A:ℝ) p ≤ hi (actualBounds nodes) 90) ∧
    (lo (actualBounds nodes) 101 ≤ trialY (P.A:ℝ) p ∧ trialY (P.A:ℝ) p ≤ hi (actualBounds nodes) 112) := by
  have h26 := bound_26 mode P hcheck hshape (by cases mode <;> decide)
  have h38 := bound_38 mode P hcheck hshape (by cases mode <;> decide)
  have h53 := bound_53 mode P hcheck hshape (by cases mode <;> decide)
  have h68 := bound_68 mode P hcheck hshape (by cases mode <;> decide)
  have h79 := bound_79 mode P hcheck hshape (by cases mode <;> decide)
  have h90 := bound_90 mode P hcheck hshape (by cases mode <;> decide)
  have h101 := bound_101 mode P hcheck hshape (by cases mode <;> decide)
  have h112 := bound_112 mode P hcheck hshape (by cases mode <;> decide)
  exact point_endpoint_bounds he hep hpE ht0 ht1 hML0 hNL0
    h26.1 h38.2 h53.1 h68.2 h79.1 h90.2 h101.1 h112.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
