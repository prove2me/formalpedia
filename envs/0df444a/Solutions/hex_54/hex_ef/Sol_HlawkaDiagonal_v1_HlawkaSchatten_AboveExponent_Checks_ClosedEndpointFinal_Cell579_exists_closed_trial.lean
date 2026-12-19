-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell579.exists_closed_trial
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:16:01.665217+00:00
-- url     : https://prove2.me/submissions/5d63106c-32ee-4976-bea4-f3ba5bd27424

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_2f.hex_a1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell579V2FinalV2
import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_e6.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFinal_LocalTrialCell579FinalV2
import Definitions.hex_f5.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFrameV2
import Definitions.hex_47.hex_5e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialMathematicsV2
import Definitions.hex_55.hex_95.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialParameterFrame
import Definitions.hex_02.hex_13.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialPayments
import Definitions.hex_6f.hex_e7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
import Definitions.hex_b3.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_8e.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientFrameV2
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Definitions.hex_6d.hex_cf.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointFrame
import Definitions.hex_04.hex_43.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointPaymentsV2
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq
import Theorems.hex_cb.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell579V2_extra_checked
import Theorems.hex_58.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell579V2_graph_checked
import Theorems.hex_0e.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialFinal_Cell579_graph_checked
import Theorems.hex_2c.hex_92.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_exists_canonical_trial
import Theorems.hex_f5.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_left_paid
import Theorems.hex_e3.hex_f5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_lower_paid
import Theorems.hex_fa.hex_06.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_parameterCheck_sound
import Theorems.hex_91.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_parameterFrame_contains
import Theorems.hex_12.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_right_paid
import Theorems.hex_1d.hex_24.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_upper_paid
import Theorems.hex_1d.hex_37.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_normalized_model_enclosed
import Theorems.hex_aa.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half0_model
import Theorems.hex_fc.hex_3f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half1_model
import Theorems.hex_9a.hex_ae.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_half2_model
import Theorems.hex_b0.hex_9c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_original_projected_trial_close
import Theorems.hex_85.hex_d3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_payments_sound
private theorem port_eq_take_drop {α : Type*} {xs ys : List α} (n : ℕ)
    (ht : xs.take n = ys.take n) (hd : xs.drop n = ys.drop n) : xs = ys := by
  calc
    xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
    _ = ys.take n ++ ys.drop n := congrArg₂ List.append ht hd
    _ = ys := List.take_append_drop n ys

private def portNamedGuardDecEq : DecidableEq
    HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.NamedGuard := by
  intro a b
  cases a with
  | mk la na =>
    cases b with
    | mk lb nb =>
      exact if h1 : la = lb then
        if h2 : na = nb then isTrue (by cases h1; cases h2; rfl)
        else isFalse (by intro h; cases h; exact h2 rfl)
      else isFalse (by intro h; cases h; exact h1 rfl)
attribute [local instance] portNamedGuardDecEq


namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell579
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell579
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private def parameters : Parameters := ⟨(579/200), (29/10), (4530511236057009/5000000000000000), (2287732123020789/2500000000000000), (1885055393109451/2000000000000000), (9459665051558389/10000000000000000)⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem parameters_checked : parameterCheck parameters = true := by decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem shape_checked : localTemplateCheck .full nodes parameters = true := by
  apply decide_eq_true
  apply port_eq_take_drop 32
  · decide +kernel
  ·
    apply port_eq_take_drop 32
    · decide +kernel
    ·
      apply port_eq_take_drop 32
      · decide +kernel
      ·
        apply port_eq_take_drop 32
        · decide +kernel
        ·
          apply port_eq_take_drop 32
          · decide +kernel
          ·
            apply port_eq_take_drop 32
            · decide +kernel
            ·
              apply port_eq_take_drop 32
              · decide +kernel
              ·
                apply port_eq_take_drop 32
                · decide +kernel
                ·
                  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private def finiteCheck : Bool := decide ((0:ℚ) < (boundsAt nodes 26).lo ∧ (0:ℚ) < (boundsAt nodes 53).lo ∧ (0:ℚ) < (boundsAt nodes 131).lo ∧ (0:ℚ) < (boundsAt nodes 139).lo ∧ (0:ℚ) ≤ (boundsAt nodes 150).lo ∧ (0:ℚ) < (boundsAt nodes 161).lo ∧ (0:ℚ) < (boundsAt nodes 188).lo ∧ (0:ℚ) < (boundsAt nodes 256).lo)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem finite_checked : finiteCheck = true := by decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem lower {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < lowerActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact lower_paid .full parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR hlower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem left {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < leftActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact left_paid .full parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR hleft
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem upper {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 ≤ upperActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmAR : 0 < lo (actualBounds nodes) 26 := by
    change (0:ℝ) < ((boundsAt nodes 26).lo:ℝ)
    exact_mod_cast hmA
  have hnAR : 0 < lo (actualBounds nodes) 53 := by
    change (0:ℝ) < ((boundsAt nodes 53).lo:ℝ)
    exact_mod_cast hnA
  exact upper_paid .full parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmAR hnAR (by decide) hupper
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph NormalizedModelFrame LocalTrialTemplate LocalTrialEnclosures
open LocalTrialFinal.Cell579
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem right {p : ℝ} (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    0 < rightActual parameters p := by
  have hq := of_decide_eq_true finite_checked
  rcases hq with ⟨hmA,hnA,hlower,hleft,hupper,hmB,hnB,hright⟩
  have hmBR : 0 < lo (actualBounds nodes) 161 := by
    change (0:ℝ) < ((boundsAt nodes 161).lo:ℝ)
    exact_mod_cast hmB
  have hnBR : 0 < lo (actualBounds nodes) 188 := by
    change (0:ℝ) < ((boundsAt nodes 188).lo:ℝ)
    exact_mod_cast hnB
  exact right_paid parameters graph_checked shape_checked (parameterCheck_sound parameters parameters_checked)
    hep hpE hmBR hnBR hright
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal.Cell579
open HlawkaSchatten HlawkaSchatten.AboveExponent
open LocalTrialTemplate Set
open LocalTrialFramesFinal.Cell579
private theorem exists_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧
      m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hA : (7/10:ℝ) < (parameters.A:ℝ) := by norm_num [parameters]
  apply exists_canonical_trial parameters hp (parameterCheck_sound parameters parameters_checked) hA
    (LocalTrialFramesFinal.Cell579.lower hep hpE) (LocalTrialFramesFinal.Cell579.left hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell579.upper hep hpE)
  · exact Or.inl (LocalTrialFramesFinal.Cell579.right hep hpE)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialCyclicFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal.Cell579
open HlawkaSchatten HlawkaSchatten.AboveExponent
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph LocalTrialTemplate Set
open LocalTrialFramesFinal.Cell579
private theorem frame_parameters_checked : EndpointFinal.Cell579V2.inputs.toList = parameterFrame parameters := by
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal.Cell579
open HlawkaSchatten HlawkaSchatten.AboveExponent
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph LocalTrialTemplate Set
open LocalTrialFramesFinal.Cell579
private theorem exists_framed_trial {p : ℝ} (hp : criticalExponent < p)
    (hep : (parameters.e:ℝ) ≤ p) (hpE : p ≤ (parameters.E:ℝ)) :
    ∃ tau m : ℝ, List.Forall₂ Contains EndpointFinal.Cell579V2.inputs.toList [p,tau,m] ∧
      tau ∈ Ioo (parameters.A:ℝ) (parameters.B:ℝ) ∧ m ∈ Ioc (parameters.l:ℝ) (parameters.u:ℝ) ∧
      m < 1 ∧ cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  obtain ⟨tau,m,ht,hm,hm1,hcost,hslope⟩ := LocalTrialCyclicFinal.Cell579.exists_trial hp hep hpE
  refine ⟨tau,m,?_,ht,hm,hm1,hcost,hslope⟩
  rw [frame_parameters_checked]
  exact parameterFrame_contains parameters hep hpE ht hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFramedFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed NormalizedModelFrame
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem shape_checked : normalizedShapeCheck EndpointFinal.Cell579V2.nodes = true := by
  apply decide_eq_true
  apply port_eq_take_drop 32
  · decide +kernel
  ·
    apply port_eq_take_drop 32
    · decide +kernel
    ·
      apply port_eq_take_drop 32
      · decide +kernel
      ·
        decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed NormalizedModelFrame
private theorem normalized_enclosed (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell579V2.inputs.toList [p,tau,mu]) :
    NormalizedModelEnclosed EndpointFinal.Cell579V2.nodes p tau mu := by
  apply normalized_model_enclosed p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell579V2.graph_checked) shape_checked
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed ProjectedCoefficientTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem shape_checked : projectedTemplateCheck EndpointFinal.Cell579V2.nodes (57891/200000) = true := by
  apply decide_eq_true
  apply port_eq_take_drop 32
  · decide +kernel
  ·
    apply port_eq_take_drop 32
    · decide +kernel
    ·
      apply port_eq_take_drop 32
      · decide +kernel
      ·
        apply port_eq_take_drop 32
        · decide +kernel
        ·
          apply port_eq_take_drop 32
          · decide +kernel
          ·
            apply port_eq_take_drop 32
            · decide +kernel
            ·
              apply port_eq_take_drop 32
              · decide +kernel
              ·
                apply port_eq_take_drop 32
                · decide +kernel
                ·
                  apply port_eq_take_drop 32
                  · decide +kernel
                  ·
                    apply port_eq_take_drop 32
                    · decide +kernel
                    ·
                      apply port_eq_take_drop 32
                      · decide +kernel
                      ·
                        apply port_eq_take_drop 32
                        · decide +kernel
                        ·
                          apply port_eq_take_drop 32
                          · decide +kernel
                          ·
                            apply port_eq_take_drop 32
                            · decide +kernel
                            ·
                              apply port_eq_take_drop 32
                              · decide +kernel
                              ·
                                apply port_eq_take_drop 32
                                · decide +kernel
                                ·
                                  apply port_eq_take_drop 32
                                  · decide +kernel
                                  ·
                                    apply port_eq_take_drop 32
                                    · decide +kernel
                                    ·
                                      apply port_eq_take_drop 32
                                      · decide +kernel
                                      ·
                                        apply port_eq_take_drop 32
                                        · decide +kernel
                                        ·
                                          apply port_eq_take_drop 32
                                          · decide +kernel
                                          ·
                                            apply port_eq_take_drop 32
                                            · decide +kernel
                                            ·
                                              apply port_eq_take_drop 32
                                              · decide +kernel
                                              ·
                                                apply port_eq_take_drop 32
                                                · decide +kernel
                                                ·
                                                  apply port_eq_take_drop 32
                                                  · decide +kernel
                                                  ·
                                                    apply port_eq_take_drop 32
                                                    · decide +kernel
                                                    ·
                                                      apply port_eq_take_drop 32
                                                      · decide +kernel
                                                      ·
                                                        apply port_eq_take_drop 32
                                                        · decide +kernel
                                                        ·
                                                          apply port_eq_take_drop 32
                                                          · decide +kernel
                                                          ·
                                                            apply port_eq_take_drop 32
                                                            · decide +kernel
                                                            ·
                                                              apply port_eq_take_drop 32
                                                              · decide +kernel
                                                              ·
                                                                apply port_eq_take_drop 32
                                                                · decide +kernel
                                                                ·
                                                                  apply port_eq_take_drop 32
                                                                  · decide +kernel
                                                                  ·
                                                                    decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed ProjectedEndpointTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem shape_checked : endpointTemplateCheck EndpointFinal.Cell579V2.nodes (57891/200000) (34805464216270663/10000000000000000) = true := by
  apply decide_eq_true
  apply port_eq_take_drop 32
  · decide +kernel
  ·
    apply port_eq_take_drop 32
    · decide +kernel
    ·
      apply port_eq_take_drop 32
      · decide +kernel
      ·
        apply port_eq_take_drop 32
        · decide +kernel
        ·
          apply port_eq_take_drop 32
          · decide +kernel
          ·
            apply port_eq_take_drop 32
            · decide +kernel
            ·
              apply port_eq_take_drop 32
              · decide +kernel
              ·
                apply port_eq_take_drop 32
                · decide +kernel
                ·
                  apply port_eq_take_drop 32
                  · decide +kernel
                  ·
                    apply port_eq_take_drop 32
                    · decide +kernel
                    ·
                      apply port_eq_take_drop 32
                      · decide +kernel
                      ·
                        apply port_eq_take_drop 32
                        · decide +kernel
                        ·
                          apply port_eq_take_drop 32
                          · decide +kernel
                          ·
                            apply port_eq_take_drop 32
                            · decide +kernel
                            ·
                              apply port_eq_take_drop 32
                              · decide +kernel
                              ·
                                apply port_eq_take_drop 32
                                · decide +kernel
                                ·
                                  apply port_eq_take_drop 32
                                  · decide +kernel
                                  ·
                                    apply port_eq_take_drop 32
                                    · decide +kernel
                                    ·
                                      apply port_eq_take_drop 32
                                      · decide +kernel
                                      ·
                                        apply port_eq_take_drop 32
                                        · decide +kernel
                                        ·
                                          apply port_eq_take_drop 32
                                          · decide +kernel
                                          ·
                                            apply port_eq_take_drop 32
                                            · decide +kernel
                                            ·
                                              apply port_eq_take_drop 32
                                              · decide +kernel
                                              ·
                                                apply port_eq_take_drop 32
                                                · decide +kernel
                                                ·
                                                  apply port_eq_take_drop 32
                                                  · decide +kernel
                                                  ·
                                                    apply port_eq_take_drop 32
                                                    · decide +kernel
                                                    ·
                                                      apply port_eq_take_drop 32
                                                      · decide +kernel
                                                      ·
                                                        apply port_eq_take_drop 32
                                                        · decide +kernel
                                                        ·
                                                          apply port_eq_take_drop 32
                                                          · decide +kernel
                                                          ·
                                                            apply port_eq_take_drop 32
                                                            · decide +kernel
                                                            ·
                                                              apply port_eq_take_drop 32
                                                              · decide +kernel
                                                              ·
                                                                apply port_eq_take_drop 32
                                                                · decide +kernel
                                                                ·
                                                                  apply port_eq_take_drop 32
                                                                  · decide +kernel
                                                                  ·
                                                                    decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell579
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed ProjectedEndpointTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem payments (p tau mu : ℝ)
    (hframe : List.Forall₂ Contains EndpointFinal.Cell579V2.inputs.toList [p,tau,mu]) :
    Payments (actualBounds EndpointFinal.Cell579V2.nodes) (57891/200000) (34805464216270663/10000000000000000) p tau := by
  apply payments_sound (57891/200000) (34805464216270663/10000000000000000) p tau mu hframe
    (by simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell579V2.graph_checked) shape_checked
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (List.all_eq_true.mp EndpointFinal.Cell579V2.extra_checked) ⟨false,801⟩ (by simp [EndpointFinal.Cell579V2.extraGuards])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointFramesFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell579
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem trial_close {p tau mu : ℝ}
    (hframe : List.Forall₂ Contains EndpointFinal.Cell579V2.inputs.toList [p,tau,mu])
    (hep : ((579/200) : ℝ) ≤ p) (hpE : p ≤ ((29/10) : ℝ))
    (hpC : criticalExponent < p) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hcost : cyclicCostPerInput p mu tau = 0) (hslope : cyclicCostSlope p mu tau = 0)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    : mu ≤ sharpReciprocal p := by
  have hr := (NormalizedFramesFinal.Cell579.normalized_enclosed p tau mu hframe).r_bound.2
  change (normalizedModel p tau 0).r ≤ (((469488763942991/10000000000000000) : ℚ) : ℝ) at hr
  have hc : graphCheck EndpointFinal.Cell579V2.inputs.toList EndpointFinal.Cell579V2.nodes EndpointFinal.Cell579V2.guards = true := by
    simpa only [indexedGraphCheck_eq] using EndpointFinal.Cell579V2.graph_checked
  have hh0 : 0 ≤ ProjectedCoefficientTemplate.v160 (ProjectedCoefficientTemplate.actualBounds EndpointFinal.Cell579V2.nodes) (57891/200000) p tau mu := by
    rw [ProjectedCoefficientTemplate.half0_model]
    change 0 ≤ (((6754245833800031/10000000000000000) : ℚ) : ℝ) - (1/2 : ℝ)
    norm_num
  have hh1 : 0 ≤ ProjectedCoefficientTemplate.v281 (ProjectedCoefficientTemplate.actualBounds EndpointFinal.Cell579V2.nodes) (57891/200000) p tau mu := by
    rw [ProjectedCoefficientTemplate.half1_model]
    change 0 ≤ (1/2 : ℝ) - (((2598329940529027/10000000000000000) : ℚ) : ℝ)
    norm_num
  have hh2 : 0 ≤ ProjectedCoefficientTemplate.v406 (ProjectedCoefficientTemplate.actualBounds EndpointFinal.Cell579V2.nodes) (57891/200000) p tau mu := by
    rw [ProjectedCoefficientTemplate.half2_model]
    change 0 ≤ (1/2 : ℝ) - (((57891/200000) : ℚ) : ℝ)
    norm_num
  apply ProjectedEndpointTemplate.original_projected_trial_close (row := (579,(579/200:ℚ),(469488763942991/10000000000000000:ℚ))) (X := X) (57891/200000) (34805464216270663/10000000000000000) p tau mu hframe hc
    ProjectedEndpointFramesFinal.Cell579.shape_checked ProjectedCoefficientFramesFinal.Cell579.shape_checked (ProjectedEndpointFramesFinal.Cell579.payments p tau mu hframe)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact hh0
  · exact hh1
  · exact hh2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · convert hep using 1 <;> norm_num
  · exact hr
  · linarith only [hep]
  · linarith only [hpE]
  · exact ht
  · exact hmu0
  · exact hmu1
  · norm_num
  · exact hN
  · exact hdiag
  · exact hother
  · exact hW
  · exact hhead
  · exact hTV
  · exact hpC
  · decide +kernel
  · exact hcost
  · exact hslope
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell579

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell579
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph ArithmeticGraph.Indexed SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.solution {p : ℝ} (hpC : criticalExponent < p)
    (hep : ((579/200) : ℝ) ≤ p) (hpE : p ≤ ((29/10) : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    : ∃ tau mu : ℝ, List.Forall₂ Contains EndpointFinal.Cell579V2.inputs.toList [p,tau,mu] ∧
      cyclicCostPerInput p mu tau = 0 ∧ cyclicCostSlope p mu tau = 0 ∧ mu ≤ sharpReciprocal p := by
  have hep0 : (LocalTrialFramesFinal.Cell579.parameters.e:ℝ) ≤ p := by simpa [LocalTrialFramesFinal.Cell579.parameters] using hep
  have hpE0 : p ≤ (LocalTrialFramesFinal.Cell579.parameters.E:ℝ) := by simpa [LocalTrialFramesFinal.Cell579.parameters] using hpE
  obtain ⟨tau,mu,hframe,ht,hm,hm1,hcost,hslope⟩ := LocalTrialFramedFinal.Cell579.exists_framed_trial hpC hep0 hpE0
  have hA : (7/10:ℝ) < (LocalTrialFramesFinal.Cell579.parameters.A:ℝ) := by norm_num [LocalTrialFramesFinal.Cell579.parameters]
  have hB : (LocalTrialFramesFinal.Cell579.parameters.B:ℝ) ≤ 1 := by norm_num [LocalTrialFramesFinal.Cell579.parameters]
  have hl : (0:ℝ) ≤ (LocalTrialFramesFinal.Cell579.parameters.l:ℝ) := by norm_num [LocalTrialFramesFinal.Cell579.parameters]
  refine ⟨tau,mu,hframe,hcost,hslope,?_⟩
  exact trial_close hframe hep hpE hpC ⟨lt_trans hA ht.1,lt_of_lt_of_le ht.2 hB⟩
    (le_trans hl hm.1.le) hm1.le hcost hslope X hN hdiag hother hW hhead hTV
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ClosedEndpointFinal.Cell579
