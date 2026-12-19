-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541.prefix_79
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T12:19:00.685864+00:00
-- url     : https://prove2.me/submissions/9a922c72-74de-436a-acab-31e0ef34da6c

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
import Theorems.hex_8f.hex_f1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_prefix_59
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
private theorem prefix_60 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 60) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 60 =
      EndpointFinal.Cell541V2.nodes.take 59 ++
        [EndpointFinal.Cell541V2.nodes.getD 59 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_59 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_61 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 61) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 61 =
      EndpointFinal.Cell541V2.nodes.take 60 ++
        [EndpointFinal.Cell541V2.nodes.getD 60 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_60 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_62 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 62) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 62 =
      EndpointFinal.Cell541V2.nodes.take 61 ++
        [EndpointFinal.Cell541V2.nodes.getD 61 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_61 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_63 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 63) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 63 =
      EndpointFinal.Cell541V2.nodes.take 62 ++
        [EndpointFinal.Cell541V2.nodes.getD 62 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_62 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_64 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 64) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 64 =
      EndpointFinal.Cell541V2.nodes.take 63 ++
        [EndpointFinal.Cell541V2.nodes.getD 63 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_63 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_65 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 65) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 65 =
      EndpointFinal.Cell541V2.nodes.take 64 ++
        [EndpointFinal.Cell541V2.nodes.getD 64 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_64 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_66 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 66) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 66 =
      EndpointFinal.Cell541V2.nodes.take 65 ++
        [EndpointFinal.Cell541V2.nodes.getD 65 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_65 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_67 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 67) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 67 =
      EndpointFinal.Cell541V2.nodes.take 66 ++
        [EndpointFinal.Cell541V2.nodes.getD 66 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_66 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_68 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 68) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 68 =
      EndpointFinal.Cell541V2.nodes.take 67 ++
        [EndpointFinal.Cell541V2.nodes.getD 67 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_67 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_69 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 69) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 69 =
      EndpointFinal.Cell541V2.nodes.take 68 ++
        [EndpointFinal.Cell541V2.nodes.getD 68 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_68 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_70 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 70) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 70 =
      EndpointFinal.Cell541V2.nodes.take 69 ++
        [EndpointFinal.Cell541V2.nodes.getD 69 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_69 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_71 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 71) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 71 =
      EndpointFinal.Cell541V2.nodes.take 70 ++
        [EndpointFinal.Cell541V2.nodes.getD 70 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_70 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_72 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 72) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 72 =
      EndpointFinal.Cell541V2.nodes.take 71 ++
        [EndpointFinal.Cell541V2.nodes.getD 71 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_71 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_73 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 73) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 73 =
      EndpointFinal.Cell541V2.nodes.take 72 ++
        [EndpointFinal.Cell541V2.nodes.getD 72 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_72 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_74 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 74) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 74 =
      EndpointFinal.Cell541V2.nodes.take 73 ++
        [EndpointFinal.Cell541V2.nodes.getD 73 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_73 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_75 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 75) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 75 =
      EndpointFinal.Cell541V2.nodes.take 74 ++
        [EndpointFinal.Cell541V2.nodes.getD 74 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_74 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_76 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 76) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 76 =
      EndpointFinal.Cell541V2.nodes.take 75 ++
        [EndpointFinal.Cell541V2.nodes.getD 75 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_75 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_77 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 77) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 77 =
      EndpointFinal.Cell541V2.nodes.take 76 ++
        [EndpointFinal.Cell541V2.nodes.getD 76 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_76 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_78 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 78) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 78 =
      EndpointFinal.Cell541V2.nodes.take 77 ++
        [EndpointFinal.Cell541V2.nodes.getD 77 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_77 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 79) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 79 =
      EndpointFinal.Cell541V2.nodes.take 78 ++
        [EndpointFinal.Cell541V2.nodes.getD 78 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_78 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
