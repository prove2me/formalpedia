-- Prove2me | solution 2 for GlobalTheory.SnFam.famNG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:42.169439+00:00
-- url     : https://prove2.me/submissions/4896bf65-941d-4a3c-8de8-06bf1aee9a92

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericTermClassesEqRowsInDoubleCosetStatement
import Definitions.hex_2d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericFamilyClassesDetermineRows
import Definitions.hex_63.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOneTermsFamilyCutByDefect
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_NGClass_ngClass_rows
import Theorems.hex_df.hex_a1.Thm_GlobalTheory_T_nonGeneric_term_classes_eq_rows_in_double_coset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open GlobalTheory GlobalTheory.SnFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SnFam
theorem _root_.solution : FamNG := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, fun C' Cl _ _ D large₂ X Y u u' hC => ?_⟩
  have hT : ConcTie X Y := hC.2.2
  exact ⟨rfl, GlobalTheory.T.nonGeneric_term_classes_eq_rows_in_double_coset D X Y u u' hT, (GlobalTheory.NGClass.ngClass_rows D X Y u u' hT).2.1⟩
end GlobalTheory.SnFam
