-- Prove2me | solution 1 for GlobalTheory.Fc.PeriodEntriesOverColumns.row_aPtTw_of_overCols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:21:22.759477+00:00
-- url     : https://prove2.me/submissions/01942ae6-8be6-4d04-9fb2-6f7ba3b63c60

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPointRowAdmissibleTrueColumnsStatement
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainEvaluationRationalIntegralBundlePoin
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_1c.hex_12.Thm_Formalism_FourierDecayAlt_P_S6x3_tw_eq
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_1b.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_tw_eq
import Theorems.hex_25.hex_05.Thm_Formalism_MainNotions_Closed_of_all
import Theorems.hex_1e.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_all
import Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_Fc_validForConstructedPointClasses_eventuallyWorkingClass
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_57.hex_b8.Thm_GlobalTheory_T_property_at_constructedPoints_of_trueColumnsView
import Theorems.hex_3f.hex_bc.Thm_GlobalTheory_T_twistedPointRow_admissible_trueColumns


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.PeriodEntriesOverColumns
namespace GlobalTheory.Fc.PeriodEntriesOverColumns
theorem _root_.solution : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), PeriodEntriesOverColumns.TwistedPointAtBundlePoints Q Lk := by
  intro Q hQ Bd Lk
  have h0 : Row0 Q (EvC fun D O => Formalism.L2.G.Adm2InU.TwistedPointIntegral D O.ex.tw) := by
    apply validForConstructedPointClasses_eventuallyWorkingClass
    refine EvP.of_all fun _ K _ β hβ => ?_
    have hc : β.Is HasCols := hQ K β.X β.f β.T β.c hβ
    refine GlobalTheory.T.property_at_constructedPoints_of_trueColumnsView (fun D O => Formalism.L2.G.Adm2InU.TwistedPointIntegral D O.ex.tw) ?_ K β hc
    intro B f T w Z O nch hv _ _
    rw [hv.tw_eq]
    exact GlobalTheory.T.twistedPointRow_admissible_trueColumns w.I w.ok w.l Z w.l0
  exact h0.row Lk
end GlobalTheory.Fc.PeriodEntriesOverColumns
