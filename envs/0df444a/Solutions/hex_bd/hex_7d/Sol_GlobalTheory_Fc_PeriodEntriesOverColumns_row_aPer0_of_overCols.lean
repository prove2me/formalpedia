-- Prove2me | solution 1 for GlobalTheory.Fc.PeriodEntriesOverColumns.row_aPer0_of_overCols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:25:00.317078+00:00
-- url     : https://prove2.me/submissions/8cb0f6dd-bb52-4fd6-a399-3ca47300dd9c

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodAdmissibleOfIntegralPeriodRowsStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumns
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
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
import Theorems.hex_ed.hex_06.Thm_GlobalTheory_T_periodClassSumWeyl_of_rowInt
import Theorems.hex_57.hex_b8.Thm_GlobalTheory_T_property_at_constructedPoints_of_trueColumnsView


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
namespace GlobalTheory.Fc.PeriodEntriesOverColumns
theorem _root_.solution :
    ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), PeriodEntriesOverColumns.PeriodAtZeroAtBundlePoints Q Lk := by
  intro Q hQ Bd Lk
  have h : Row0 Q (EvC fun D _ => Formalism.MainNotions.WeightDegreeSizes.PeriodClassSumWeyl D) :=
    validForConstructedPointClasses_eventuallyWorkingClass (EvP.of_all fun _ K _ β hq =>
      GlobalTheory.T.property_at_constructedPoints_of_trueColumnsView (fun D _ => Formalism.MainNotions.WeightDegreeSizes.PeriodClassSumWeyl D)
        (fun _ _ _ w Z _ _ hv _ _ => GlobalTheory.T.periodClassSumWeyl_of_rowInt w.I w.ok w.pins w.l Z hv.rowInt) K β (hQ _ _ _ _ _ hq))
  exact h.row Lk
end GlobalTheory.Fc.PeriodEntriesOverColumns
