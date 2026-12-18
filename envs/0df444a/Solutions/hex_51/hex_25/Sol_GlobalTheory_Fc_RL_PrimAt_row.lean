-- Prove2me | solution 1 for GlobalTheory.Fc.RL.PrimAt.row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:57:27.363882+00:00
-- url     : https://prove2.me/submissions/acd83e8a-feb0-454d-bcc7-71fee2eb7894

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_e5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryHPAAtParameters
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_Fc_RL_PrimAt_of_wit
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_25.hex_05.Thm_Formalism_MainNotions_Closed_of_all
import Theorems.hex_1e.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_all
import Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL GlobalTheory.Fc.RL.PrimAt
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Prm hL}
namespace GlobalTheory.Fc.RL.PrimAt
theorem _root_.solution (p : Prm hL) (Q : V4.Slot) : R1.PeriodAdmissibilityAtBundlePoints Q (IsLinked p) := by
  refine RowE.row (R := R1.P_hPA) (RowE.of_all fun κ K β c b _ _ hl => ?_)
  obtain ⟨q, b', ⟨w⟩, he⟩ := hl
  have := congrArg (fun s : Σ (D : D7) (O : Obj D), Bundle D O c => R1.P_hPA s.1 s.2.1 c s.2.2) he
  exact cast this.symm (of_wit w)
end GlobalTheory.Fc.RL.PrimAt
