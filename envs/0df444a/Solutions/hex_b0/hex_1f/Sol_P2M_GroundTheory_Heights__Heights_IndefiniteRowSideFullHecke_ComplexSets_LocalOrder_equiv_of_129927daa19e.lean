-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalOrder_equiv_of_129927daa19e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T05:04:38.059503+00:00
-- url     : https://prove2.me/submissions/70780806-6b7a-4b45-8f6e-233547348e4a

import Mathlib
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
import Definitions.hex_3f.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_EqZeroOfMemZeroLocusLineOriginIdeal
import Definitions.hex_bd.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_ImportsBis
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_1a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsLocalBranches
import Definitions.hex_6c.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_UnfoldingFormOfMatrix
import Theorems.hex_3f.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalOrder_unfolding_form_of_matrix_88c29d0eb87d
import Theorems.hex_cd.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_LocalOrder_unfolding_matrix_of_form_3208b0564a63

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
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace LocalOrder
theorem _root_.solution (hB : BranchesToGoodPosition.Statement)
    (hG : GoodPositionToBranches.Statement) :
    GroundTheory.Heights₂.Heights.LocalOrder.Statement ↔
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.LocalOrder.Statement :=
  ⟨LocalOrder.unfolding_matrix_of_form hG, LocalOrder.unfolding_form_of_matrix hB⟩
end LocalOrder
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
