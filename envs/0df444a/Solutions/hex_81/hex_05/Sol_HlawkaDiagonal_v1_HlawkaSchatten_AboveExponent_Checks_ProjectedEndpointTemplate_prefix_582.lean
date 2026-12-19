-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.prefix_582
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T11:26:49.739576+00:00
-- url     : https://prove2.me/submissions/5d75ffef-e672-4415-adb3-9aef7890d6e1

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Definitions.hex_29.hex_06.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointTemplate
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
import Theorems.hex_22.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_eval_skeleton
import Theorems.hex_33.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_prefix_562
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_563 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 563) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 563 = (skeleton B thetaQ Dq).take 562 ++
      [(skeleton B thetaQ Dq).getD 562 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_562 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_564 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 564) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 564 = (skeleton B thetaQ Dq).take 563 ++
      [(skeleton B thetaQ Dq).getD 563 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_563 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_565 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 565) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 565 = (skeleton B thetaQ Dq).take 564 ++
      [(skeleton B thetaQ Dq).getD 564 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_564 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_566 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 566) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 566 = (skeleton B thetaQ Dq).take 565 ++
      [(skeleton B thetaQ Dq).getD 565 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_565 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_567 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 567) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 567 = (skeleton B thetaQ Dq).take 566 ++
      [(skeleton B thetaQ Dq).getD 566 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_566 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_568 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 568) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 568 = (skeleton B thetaQ Dq).take 567 ++
      [(skeleton B thetaQ Dq).getD 567 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_567 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_569 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 569) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 569 = (skeleton B thetaQ Dq).take 568 ++
      [(skeleton B thetaQ Dq).getD 568 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_568 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_570 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 570) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 570 = (skeleton B thetaQ Dq).take 569 ++
      [(skeleton B thetaQ Dq).getD 569 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_569 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_571 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 571) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 571 = (skeleton B thetaQ Dq).take 570 ++
      [(skeleton B thetaQ Dq).getD 570 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_570 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_572 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 572) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 572 = (skeleton B thetaQ Dq).take 571 ++
      [(skeleton B thetaQ Dq).getD 571 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_571 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_573 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 573) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 573 = (skeleton B thetaQ Dq).take 572 ++
      [(skeleton B thetaQ Dq).getD 572 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_572 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_574 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 574) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 574 = (skeleton B thetaQ Dq).take 573 ++
      [(skeleton B thetaQ Dq).getD 573 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_573 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_575 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 575) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 575 = (skeleton B thetaQ Dq).take 574 ++
      [(skeleton B thetaQ Dq).getD 574 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_574 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_576 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 576) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 576 = (skeleton B thetaQ Dq).take 575 ++
      [(skeleton B thetaQ Dq).getD 575 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_575 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_577 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 577) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 577 = (skeleton B thetaQ Dq).take 576 ++
      [(skeleton B thetaQ Dq).getD 576 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_576 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_578 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 578) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu), (v577 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 578 = (skeleton B thetaQ Dq).take 577 ++
      [(skeleton B thetaQ Dq).getD 577 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_577 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_579 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 579) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu), (v577 B thetaQ Dq p tau mu), (v578 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 579 = (skeleton B thetaQ Dq).take 578 ++
      [(skeleton B thetaQ Dq).getD 578 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_578 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_580 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 580) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu), (v577 B thetaQ Dq p tau mu), (v578 B thetaQ Dq p tau mu), (v579 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 580 = (skeleton B thetaQ Dq).take 579 ++
      [(skeleton B thetaQ Dq).getD 579 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_579 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_581 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 581) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu), (v577 B thetaQ Dq p tau mu), (v578 B thetaQ Dq p tau mu), (v579 B thetaQ Dq p tau mu), (v580 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 581 = (skeleton B thetaQ Dq).take 580 ++
      [(skeleton B thetaQ Dq).getD 580 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_580 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 582) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu), (v577 B thetaQ Dq p tau mu), (v578 B thetaQ Dq p tau mu), (v579 B thetaQ Dq p tau mu), (v580 B thetaQ Dq p tau mu), (v581 B thetaQ Dq p tau mu)]) := by
  have hs : (skeleton B thetaQ Dq).take 582 = (skeleton B thetaQ Dq).take 581 ++
      [(skeleton B thetaQ Dq).getD 581 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_581 B thetaQ Dq p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
