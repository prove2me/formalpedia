-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ComplexSets.DiscCover.mem_line_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T12:24:25.367397+00:00
-- url     : https://prove2.me/submissions/e566b3ce-87db-45e1-a354-130268cf8f9b

import Mathlib
import Definitions.hex_d2.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_AnalyticGerm
import Definitions.hex_7a.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFiniteGermProjectionOpenAt
import Definitions.hex_a4.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIrreducibleGermPrimitiveForm
import Definitions.hex_9b.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPrimitiveFormSheetedOffDiscriminant
import Definitions.hex_7c.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StUnbranchedProperCountConstant
import Definitions.hex_e9.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCentredDiscCoverCurve
import Definitions.hex_a9.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteProjectionPushforward
import Theorems.hex_70.hex_2d.Thm_GlobalTheory_CompanionTheory_ComplexSets_DiscCover_line_dist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ComplexSets GlobalTheory.CompanionTheory.ComplexSets.DiscCover
open Metric
namespace GlobalTheory.CompanionTheory.ComplexSets.DiscCover
theorem _root_.solution {y c : Fin 1 → ℂ} {ρ : ℝ} : y ∈ ball c ρ ↔ y 0 ∈ ball (c 0) ρ := by
  simp only [mem_ball, line_dist]
end GlobalTheory.CompanionTheory.ComplexSets.DiscCover
