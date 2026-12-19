-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541.prefix_59
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T12:17:14.017229+00:00
-- url     : https://prove2.me/submissions/6afbcfbf-cce3-4712-b3f3-93d17bf8520c

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_05.hex_ed.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell541V2
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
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
import Theorems.hex_54.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_prefix_39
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_40 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 40) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 40 =
      EndpointFinal.Cell541V2.nodes.take 39 ++
        [EndpointFinal.Cell541V2.nodes.getD 39 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_39 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_41 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 41) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 41 =
      EndpointFinal.Cell541V2.nodes.take 40 ++
        [EndpointFinal.Cell541V2.nodes.getD 40 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_40 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_42 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 42) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 42 =
      EndpointFinal.Cell541V2.nodes.take 41 ++
        [EndpointFinal.Cell541V2.nodes.getD 41 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_41 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_43 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 43) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 43 =
      EndpointFinal.Cell541V2.nodes.take 42 ++
        [EndpointFinal.Cell541V2.nodes.getD 42 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_42 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_44 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 44) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 44 =
      EndpointFinal.Cell541V2.nodes.take 43 ++
        [EndpointFinal.Cell541V2.nodes.getD 43 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_43 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_45 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 45) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 45 =
      EndpointFinal.Cell541V2.nodes.take 44 ++
        [EndpointFinal.Cell541V2.nodes.getD 44 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_44 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_46 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 46) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 46 =
      EndpointFinal.Cell541V2.nodes.take 45 ++
        [EndpointFinal.Cell541V2.nodes.getD 45 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_45 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_47 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 47) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 47 =
      EndpointFinal.Cell541V2.nodes.take 46 ++
        [EndpointFinal.Cell541V2.nodes.getD 46 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_46 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_48 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 48) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 48 =
      EndpointFinal.Cell541V2.nodes.take 47 ++
        [EndpointFinal.Cell541V2.nodes.getD 47 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_47 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_49 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 49) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 49 =
      EndpointFinal.Cell541V2.nodes.take 48 ++
        [EndpointFinal.Cell541V2.nodes.getD 48 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_48 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_50 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 50) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 50 =
      EndpointFinal.Cell541V2.nodes.take 49 ++
        [EndpointFinal.Cell541V2.nodes.getD 49 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_49 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_51 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 51) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 51 =
      EndpointFinal.Cell541V2.nodes.take 50 ++
        [EndpointFinal.Cell541V2.nodes.getD 50 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_50 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_52 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 52) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 52 =
      EndpointFinal.Cell541V2.nodes.take 51 ++
        [EndpointFinal.Cell541V2.nodes.getD 51 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_51 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_53 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 53) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 53 =
      EndpointFinal.Cell541V2.nodes.take 52 ++
        [EndpointFinal.Cell541V2.nodes.getD 52 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_52 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_54 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 54) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 54 =
      EndpointFinal.Cell541V2.nodes.take 53 ++
        [EndpointFinal.Cell541V2.nodes.getD 53 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_53 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_55 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 55) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 55 =
      EndpointFinal.Cell541V2.nodes.take 54 ++
        [EndpointFinal.Cell541V2.nodes.getD 54 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_54 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_56 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 56) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 56 =
      EndpointFinal.Cell541V2.nodes.take 55 ++
        [EndpointFinal.Cell541V2.nodes.getD 55 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_55 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_57 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 57) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 57 =
      EndpointFinal.Cell541V2.nodes.take 56 ++
        [EndpointFinal.Cell541V2.nodes.getD 56 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_56 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_58 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 58) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 58 =
      EndpointFinal.Cell541V2.nodes.take 57 ++
        [EndpointFinal.Cell541V2.nodes.getD 57 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_57 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 59) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 59 =
      EndpointFinal.Cell541V2.nodes.take 58 ++
        [EndpointFinal.Cell541V2.nodes.getD 58 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_58 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
