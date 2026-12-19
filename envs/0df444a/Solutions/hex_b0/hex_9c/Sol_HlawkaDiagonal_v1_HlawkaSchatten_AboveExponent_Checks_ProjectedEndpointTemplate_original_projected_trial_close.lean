-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.original_projected_trial_close
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:00:46.963488+00:00
-- url     : https://prove2.me/submissions/f7c9222e-10ab-4ae4-a97f-6e913e4cd263

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_8e.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientFrameV2
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Definitions.hex_6d.hex_cf.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointFrame
import Definitions.hex_04.hex_43.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointPaymentsV2
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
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
import Theorems.hex_16.hex_a8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_original_closing_bracket
import Theorems.hex_7d.hex_9d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_original_projected_cost_nonnegative
import Theorems.hex_19.hex_7b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_cost_eq
import Theorems.hex_96.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_stationarity
import Theorems.hex_7a.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpTriple_comparison_close

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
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
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    (hpC : criticalExponent < p) (hbracket : (⟨40,120⟩ : NamedGuard) ∈ guards)
    (hcost : cyclicCostPerInput p mu tau = 0) (hslope : cyclicCostSlope p mu tau = 0) :
    mu ≤ sharpReciprocal p := by
  have hp2 : 2 < p := by linarith only [hp]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  exact sharpTriple_comparison_close hpC X mu (thetaQ : ℝ) (cyclicReference p tau)
    (cyclicReference_stationarity hp2 mu htHalf hcost hslope)
    (cyclicReference_cost_eq hp2 mu htHalf hcost)
    (ProjectedCoefficientTemplate.original_closing_bracket thetaQ p tau mu hinputs hcheck hproj
      hbracket hp2 htHalf htheta.le X hN hdiag hother)
    (original_projected_cost_nonnegative thetaQ Dq p tau mu hinputs hcheck hshape hproj hpaid
      hrequired0 hrequired1 hrequired2 hrequiredC hhalf0 hhalf1 hhalf2 hsmall hR hG
      row hrow hep hrUpper hp hp3 ht hmu0 hmu1 htheta X hN hdiag hother hW hhead hTV)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
