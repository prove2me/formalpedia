-- Prove2me | solution 1 for GlobalTheory.SourceTrans.exists_lift_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:17.79336+00:00
-- url     : https://prove2.me/submissions/241fc690-2e7d-48b3-9feb-6d115127177b

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_12.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralSourceTranslationRightMul
import Theorems.hex_1d.hex_2a.Thm_GlobalTheory_SourceTrans_suppAt_idem_of
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_SourceTrans_suppAt_single
import Theorems.hex_23.hex_9e.Thm_P2M_GlobalTheory_SourceTrans_exists_local_lift__e58346634d04
import Theorems.hex_d5.hex_17.Thm_GlobalTheory_SourceTrans_hatSelfDual_of
import Theorems.hex_4b.hex_f1.Thm_GlobalTheory_SourceTrans_suppAt_list_prod
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_88.hex_d4.Thm_GlobalTheory_CMVal_suppAt_single
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_ExportSeries_Base_admitted_mono
import Theorems.hex_1e.hex_4e.Thm_GlobalTheory_ExportSeries_DualType_dualTypePlaces_isSplitNonconjugate_of_admissible
import Theorems.hex_77.hex_00.Thm_GlobalTheory_ExportSeries_PlacesOK_mono
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemAt
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_ExportSeries_SplitSet_mono
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_ExportSeries_UnivTwist_Good_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_ExportSeries_redFn_eq_one_of_suppAt
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_f5.hex_45.Thm_GlobalTheory_ParahoricLift_prod_map_single
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_ParahoricLift_redFn_list_prod
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries.DualType
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SourceTrans
variable {D : D7} {S T : HSp D} {B : Base S T}
open Classical
namespace GlobalTheory.SourceTrans
theorem _root_.solution (hB : B.Good) {Q : Finset (Pl D.host.E)} (hQ : B.admitted Q)
    (hb : ∀ PP : ↥Q, GL (Fin S.rank) (kP PP.1)) :
    ∃ k : GA D S, k ∈ GfC S ∧ Lev.finE S k ∈ St B.F.βS ∧ SuppAt (idem Q) S k ∧
      ∀ PP : ↥Q, redFn B.F.βS PP.1 (Lev.finE S k) = hb PP := by
  have hsQ : SplitSet Q := (dualTypePlaces_isSplitNonconjugate_of_admissible hQ).mono (fun PP hP => Finset.mem_union_right _ (Finset.mem_union_right _ hP))
  have hsd := hatSelfDual_of hB.frame.sdS
  choose κ h1 h2 h3 h4 using fun PP : ↥Q => exists_local_lift' hB.frame.frS hsd (hsQ.isIdemAt PP.2) (hb PP)
  have hnd : (Finset.univ : Finset ↥Q).toList.Nodup := Finset.nodup_toList _
  have hmem : ∀ PP, PP ∈ (Finset.univ : Finset ↥Q).toList := fun PP => Finset.mem_toList.2 (Finset.mem_univ _)
  have hSt : ∀ g ∈ (Finset.univ : Finset ↥Q).toList.map κ, Lev.finE S g ∈ St B.F.βS := by
    intro g hg
    obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
    exact h3 PP
  obtain ⟨hS, hr⟩ := GlobalTheory.ParahoricLift.redFn_list_prod S B.F.βS _ hSt
  refine ⟨((Finset.univ : Finset ↥Q).toList.map κ).prod, (GfC S).list_prod_mem fun g hg => ?_, hS,
    suppAt_list_prod _ fun g hg => ?_, fun PP => ?_⟩
  · obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
    exact h2 PP
  · obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
    exact suppAt_idem_of hsQ PP.2 (h1 PP)
  · rw [hr PP.1, List.map_map, GlobalTheory.ParahoricLift.prod_map_single hnd (hmem PP) _ fun PP' hne => ?_]
    · exact h4 PP
    · exact GlobalTheory.ExportSeries.redFn_eq_one_of_suppAt B.F.βS hsQ (Finset.singleton_subset_iff.2 PP'.2) PP.2
        (fun h => hne (Subtype.ext (Finset.mem_singleton.1 h).symm)) (h3 PP') (suppAt_single (h1 PP'))
end GlobalTheory.SourceTrans
