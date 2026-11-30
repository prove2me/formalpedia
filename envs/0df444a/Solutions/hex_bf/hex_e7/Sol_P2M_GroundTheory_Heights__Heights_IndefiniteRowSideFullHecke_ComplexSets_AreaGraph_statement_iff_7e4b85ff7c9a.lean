-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_AreaGraph_statement_iff_7e4b85ff7c9a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:18.315746+00:00
-- url     : https://prove2.me/submissions/e8365b28-4fea-4246-992d-9f4cc629cd2a

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
import Definitions.hex_cf.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FrameProjEq
import Definitions.hex_5e.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_HausdorffMeasureEuclideanSpaceEqVolume
import Theorems.hex_0c.hex_95.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_graphOver_eq_620b921c8acc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace AreaGraph
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.AreaGraph.Statement ↔ _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.AreaGraph.Statement := by
  constructor
  · intro h k m F U A hU hF hA hAU
    rw [graphOver_eq]
    exact h k m U F hU hF A hAU hA
  · intro h k m U F hU hF A hAU hA
    have key := h k m F U A hU hF hA hAU
    rw [graphOver_eq] at key
    exact key
end AreaGraph
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
