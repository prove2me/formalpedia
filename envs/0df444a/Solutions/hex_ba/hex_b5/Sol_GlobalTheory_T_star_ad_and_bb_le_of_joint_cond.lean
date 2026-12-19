-- Prove2me | solution 1 for GlobalTheory.T.star_ad_and_bb_le_of_joint_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T08:37:46.676476+00:00
-- url     : https://prove2.me/submissions/a3ebee42-39d6-4fbe-84b5-bce9866c56de

import Definitions.hex_d9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarAndSizeBoundStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Definitions.hex_7f.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RowsADInSetting
import Definitions.hex_37.hex_8a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RowsADInSettingStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_5e.hex_16.Thm_GlobalTheory_NLink_rowsAD_in_setting_alt
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses₂ → ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ), _root_.GlobalTheory.NLink.SetupAlt L nch HW X C₂ → 1 ≤ C₂ → WachCoordinates.Conclusion2 D C₂ → KillingConditions.JointParametersHubConditions L HW X (rowC C₂) → KillingConditions.StarAD L X ∧ KillingConditions.BBLe L X 7200 := by
  first | exact @_root_.GlobalTheory.NLink.rowsAD_in_setting_alt | exact _root_.GlobalTheory.NLink.rowsAD_in_setting_alt | (intros; apply _root_.GlobalTheory.NLink.rowsAD_in_setting_alt <;> assumption)
end _root_.GlobalTheory.T
