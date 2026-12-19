-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.prefix_40
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:47:06.897233+00:00
-- url     : https://prove2.me/submissions/32ef0df4-56d9-4dd7-9794-1ed4610d3c76

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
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
import Theorems.hex_26.hex_6a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_prefix_20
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_21 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 21) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 21 = (skeleton B thetaQ).take 20 ++
      [(skeleton B thetaQ).getD 20 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_20 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_22 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 22) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 22 = (skeleton B thetaQ).take 21 ++
      [(skeleton B thetaQ).getD 21 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_21 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_23 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 23) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 23 = (skeleton B thetaQ).take 22 ++
      [(skeleton B thetaQ).getD 22 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_22 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_24 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 24) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 24 = (skeleton B thetaQ).take 23 ++
      [(skeleton B thetaQ).getD 23 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_23 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_25 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 25) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 25 = (skeleton B thetaQ).take 24 ++
      [(skeleton B thetaQ).getD 24 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_24 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_26 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 26) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 26 = (skeleton B thetaQ).take 25 ++
      [(skeleton B thetaQ).getD 25 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_25 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_27 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 27) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 27 = (skeleton B thetaQ).take 26 ++
      [(skeleton B thetaQ).getD 26 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_26 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_28 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 28) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 28 = (skeleton B thetaQ).take 27 ++
      [(skeleton B thetaQ).getD 27 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_27 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_29 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 29) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 29 = (skeleton B thetaQ).take 28 ++
      [(skeleton B thetaQ).getD 28 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_28 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_30 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 30) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 30 = (skeleton B thetaQ).take 29 ++
      [(skeleton B thetaQ).getD 29 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_29 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_31 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 31) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 31 = (skeleton B thetaQ).take 30 ++
      [(skeleton B thetaQ).getD 30 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_30 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_32 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 32) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 32 = (skeleton B thetaQ).take 31 ++
      [(skeleton B thetaQ).getD 31 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_31 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_33 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 33) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 33 = (skeleton B thetaQ).take 32 ++
      [(skeleton B thetaQ).getD 32 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_32 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_34 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 34) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 34 = (skeleton B thetaQ).take 33 ++
      [(skeleton B thetaQ).getD 33 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_33 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_35 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 35) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 35 = (skeleton B thetaQ).take 34 ++
      [(skeleton B thetaQ).getD 34 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_34 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_36 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 36) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 36 = (skeleton B thetaQ).take 35 ++
      [(skeleton B thetaQ).getD 35 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_35 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_37 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 37) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 37 = (skeleton B thetaQ).take 36 ++
      [(skeleton B thetaQ).getD 36 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_36 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_38 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 38) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 38 = (skeleton B thetaQ).take 37 ++
      [(skeleton B thetaQ).getD 37 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_37 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_39 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 39) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 39 = (skeleton B thetaQ).take 38 ++
      [(skeleton B thetaQ).getD 38 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_38 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 40) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 40 = (skeleton B thetaQ).take 39 ++
      [(skeleton B thetaQ).getD 39 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_39 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
