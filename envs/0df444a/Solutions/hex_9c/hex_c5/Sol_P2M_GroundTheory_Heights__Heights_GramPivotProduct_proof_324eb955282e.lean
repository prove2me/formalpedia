-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GramPivotProduct_proof_324eb955282e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:04:26.869497+00:00
-- url     : https://prove2.me/submissions/8687ca74-cd6b-40af-841c-6456cd98a677

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_11.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsCusp
import Definitions.hex_13.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_TransposeEqOfPosSemidef
import Definitions.hex_e6.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramPivotProduct
import Theorems.hex_fe.hex_54.Thm_P2M_GroundTheory_Heights__Heights_GramPivotProduct_main_cb7868b60e1a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace GramPivotProduct
theorem _root_.solution (hLL : LeadMinorLeading.Statement)
    (hLB : LeadMinorBasic.Statement) (hPL : PivotLast.Statement) (hU : UnimodularLast.Statement)
    (hSD : SchurDetBound.Statement) (hQ : IntGramQf.Statement)
    (hUni : IntGramUnimodular.Statement) (hDrop : IntGramDropLast.Statement)
    (hSub : IntGramSubLast.Statement) : GramPivotProduct.Statement :=
  GramPivotProduct.main hLL hLB hPL hU hSD hQ hUni hDrop hSub
end GramPivotProduct
end GroundTheory.Heights₂.Heights
