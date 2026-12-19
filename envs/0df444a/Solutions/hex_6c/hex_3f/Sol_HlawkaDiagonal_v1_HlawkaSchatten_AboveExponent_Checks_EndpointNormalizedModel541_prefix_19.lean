-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541.prefix_19
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T12:15:17.316817+00:00
-- url     : https://prove2.me/submissions/96b8a1e4-b23e-4b51-bad0-ce27575ec518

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
private theorem prefix_0 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 0) = some ([] : List ℝ) := by rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_1 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 1) = some [v0 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 1 =
      EndpointFinal.Cell541V2.nodes.take 0 ++
        [EndpointFinal.Cell541V2.nodes.getD 0 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_0 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_2 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 2) = some [v0 p tau mu, v1 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 2 =
      EndpointFinal.Cell541V2.nodes.take 1 ++
        [EndpointFinal.Cell541V2.nodes.getD 1 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_1 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_3 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 3) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 3 =
      EndpointFinal.Cell541V2.nodes.take 2 ++
        [EndpointFinal.Cell541V2.nodes.getD 2 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_2 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_4 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 4) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 4 =
      EndpointFinal.Cell541V2.nodes.take 3 ++
        [EndpointFinal.Cell541V2.nodes.getD 3 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_3 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_5 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 5) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 5 =
      EndpointFinal.Cell541V2.nodes.take 4 ++
        [EndpointFinal.Cell541V2.nodes.getD 4 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_4 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_6 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 6) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 6 =
      EndpointFinal.Cell541V2.nodes.take 5 ++
        [EndpointFinal.Cell541V2.nodes.getD 5 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_5 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_7 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 7) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 7 =
      EndpointFinal.Cell541V2.nodes.take 6 ++
        [EndpointFinal.Cell541V2.nodes.getD 6 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_6 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_8 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 8) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 8 =
      EndpointFinal.Cell541V2.nodes.take 7 ++
        [EndpointFinal.Cell541V2.nodes.getD 7 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_7 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_9 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 9) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 9 =
      EndpointFinal.Cell541V2.nodes.take 8 ++
        [EndpointFinal.Cell541V2.nodes.getD 8 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_8 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_10 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 10) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 10 =
      EndpointFinal.Cell541V2.nodes.take 9 ++
        [EndpointFinal.Cell541V2.nodes.getD 9 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_9 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_11 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 11) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 11 =
      EndpointFinal.Cell541V2.nodes.take 10 ++
        [EndpointFinal.Cell541V2.nodes.getD 10 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_10 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_12 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 12) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 12 =
      EndpointFinal.Cell541V2.nodes.take 11 ++
        [EndpointFinal.Cell541V2.nodes.getD 11 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_11 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_13 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 13) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 13 =
      EndpointFinal.Cell541V2.nodes.take 12 ++
        [EndpointFinal.Cell541V2.nodes.getD 12 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_12 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_14 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 14) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 14 =
      EndpointFinal.Cell541V2.nodes.take 13 ++
        [EndpointFinal.Cell541V2.nodes.getD 13 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_13 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_15 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 15) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 15 =
      EndpointFinal.Cell541V2.nodes.take 14 ++
        [EndpointFinal.Cell541V2.nodes.getD 14 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_14 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_16 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 16) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 16 =
      EndpointFinal.Cell541V2.nodes.take 15 ++
        [EndpointFinal.Cell541V2.nodes.getD 15 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_15 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_17 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 17) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 17 =
      EndpointFinal.Cell541V2.nodes.take 16 ++
        [EndpointFinal.Cell541V2.nodes.getD 16 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_16 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_18 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 18) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 18 =
      EndpointFinal.Cell541V2.nodes.take 17 ++
        [EndpointFinal.Cell541V2.nodes.getD 17 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_17 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 19) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 19 =
      EndpointFinal.Cell541V2.nodes.take 18 ++
        [EndpointFinal.Cell541V2.nodes.getD 18 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_18 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
