-- Prove2me | solution 1 for GlobalTheory.IdeleRestr.isRestrGroup_ideles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:09:10.252525+00:00
-- url     : https://prove2.me/submissions/230d04dc-e787-449a-9fde-ab1d7d80d473

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBounds
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
import Definitions.hex_e7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductStructure
import Theorems.hex_15.hex_73.Thm_GlobalTheory_IdeleRestr_comp_of_mem_fin
import Theorems.hex_d8.hex_9d.Thm_GlobalTheory_IdeleRestr_comp_of_mem_inf
import Theorems.hex_0b.hex_6e.Thm_GlobalTheory_IdeleRestr_exists_idele_comp
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_48.hex_06.Thm_GlobalTheory_Doubling_idele_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_6d.hex_14.Thm_GlobalTheory_IdeleCyl_compFin_unitAt
import Theorems.hex_38.hex_e3.Thm_GlobalTheory_IdeleCyl_compInf_unitArch
import Theorems.hex_6a.hex_f5.Thm_GlobalTheory_IdeleCyl_isCompact_cyl
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_98.hex_5b.Thm_GlobalTheory_ThK_ConeEuler_UnitsOpen_compFin_unitAt
import Theorems.hex_31.hex_fa.Thm_GlobalTheory_ThK_ConeEuler_continuous_unitAt_unitArch
import Theorems.hex_a7.hex_bc.Thm_GlobalTheory_ThK_ConeEuler_eventually_unitAt_mem_unitsAt
import Theorems.hex_07.hex_a4.Thm_GlobalTheory_ThK_ConeEuler_isOpen_setOf_forall_unitAt_mem_unitsAt
import Theorems.hex_5b.hex_35.Thm_GlobalTheory_ThK_ConeEuler_unitArch_mem
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_ThK_ConeEuler_unitAt_mem
import Theorems.hex_51.hex_9d.Thm_GlobalTheory_ThK_mem_unitsAt
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ConeSoB GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.IdeleRestr
namespace GlobalTheory.IdeleRestr
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    GlobalTheory.RestrMeas.IsRestrGroup (X := (AE F E)ˣ) (W := Unit) (V := Pl F)
      (fun _ => (unitArch F E).codRestrict (idelesAt E (evI F)) unitArch_mem)
      (fun v => (unitAt E v).codRestrict (idelesAt E (evFin F v)) (unitAt_mem v))
      (fun v => (unitsAt E v).subgroupOf (idelesAt E (evFin F v))) := by
  intro F E _ _ _ _ _
  obtain ⟨hcf, hca⟩ := continuous_unitAt_unitArch F E
  refine ⟨fun _ => hca.subtype_mk _, fun v => (hcf v).subtype_mk _, fun v => (isCompact_isOpen_unitsAt v).2,
    fun v => (isCompact_isOpen_unitsAt v).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y ha hf
    have hA : unitArch F E x = unitArch F E y := congrArg Subtype.val (ha ())
    have hF : ∀ v, unitAt E v x = unitAt E v y := fun v => congrArg Subtype.val (hf v)
    refine GlobalTheory.Doubling.idele_ext (fun w => Units.ext ?_) fun v => Units.ext ?_
    · exact (GlobalTheory.IdeleCyl.compInf_unitArch w x).symm.trans
        ((congrArg (fun l : (AE F E)ˣ => compInf F E w (l : AE F E)) hA).trans (GlobalTheory.IdeleCyl.compInf_unitArch w y))
    · exact (GlobalTheory.IdeleCyl.compFin_unitAt v x).symm.trans
        ((congrArg (fun l : (AE F E)ˣ => compFin F E v (l : AE F E)) (hF v)).trans (GlobalTheory.IdeleCyl.compFin_unitAt v y))
  · intro x
    exact (eventually_unitAt_mem_unitsAt F E x).mono fun v h => Subgroup.mem_subgroupOf.2 h
  · intro a y hy
    have hy' : ∀ᶠ v in cofinite, ((GlobalTheory.Doubling.unitFin F E v (y v).1 : Fv F v ⊗[F] E) ∈ intLoc F E v ∧
        (((GlobalTheory.Doubling.unitFin F E v (y v).1)⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) ∈ intLoc F E v) :=
      hy.mono fun v h => by
        have h' := mem_unitsAt.1 (Subgroup.mem_subgroupOf.1 h)
        exact ⟨h'.2.1, by rw [← map_inv]; exact h'.2.2⟩
    obtain ⟨x, hx1, hx2⟩ := exists_idele_comp (a ()).1 (fun v => GlobalTheory.Doubling.unitFin F E v (y v).1) hy'
    refine ⟨x, fun _ => Subtype.ext ?_, fun v => Subtype.ext ?_⟩
    · show unitArch F E x = (a ()).1
      refine GlobalTheory.Doubling.idele_ext (fun w => Units.ext ?_) fun v => Units.ext ?_
      · change compInf F E w (unitArch F E x : AE F E) = compInf F E w ((a ()).1 : AE F E)
        rw [GlobalTheory.IdeleCyl.compInf_unitArch]
        exact congrArg Units.val (hx1 w)
      · change compFin F E v (unitArch F E x : AE F E) = compFin F E v ((a ()).1 : AE F E)
        rw [comp_of_mem_inf (unitArch_mem x), comp_of_mem_inf (a ()).2]
    · show unitAt E v x = (y v).1
      refine GlobalTheory.Doubling.idele_ext (fun w => Units.ext ?_) fun u => Units.ext ?_
      · change compInf F E w (unitAt E v x : AE F E) = compInf F E w ((y v).1 : AE F E)
        rw [(comp_of_mem_fin (unitAt_mem v x)).1, (comp_of_mem_fin (y v).2).1]
      · change compFin F E u (unitAt E v x : AE F E) = compFin F E u ((y v).1 : AE F E)
        by_cases hu : u = v
        · subst hu
          rw [GlobalTheory.IdeleCyl.compFin_unitAt]
          exact congrArg Units.val (hx2 u)
        · rw [(comp_of_mem_fin (unitAt_mem v x)).2 u hu, (comp_of_mem_fin (y v).2).2 u hu]
  · exact isOpen_setOf_forall_unitAt_mem_unitsAt F E
  · intro C hC
    have h := GlobalTheory.IdeleCyl.isCompact_cyl F E ∅ (Subtype.val '' C ()) (fun _ => ∅)
      ((hC ()).image continuous_subtype_val) (fun v hv => absurd hv (Finset.notMem_empty v))
    convert h using 1
    ext l
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, h1 (), rfl⟩, fun v hv => absurd hv (Finset.notMem_empty v), fun v _ => Subgroup.mem_subgroupOf.1 (h2 v)⟩
    · rintro ⟨⟨m, hm, hml⟩, -, h3⟩
      refine ⟨fun u => ?_, fun v => Subgroup.mem_subgroupOf.2 (h3 v (Finset.notMem_empty v))⟩
      cases u
      convert hm
      exact Subtype.ext hml.symm
end GlobalTheory.IdeleRestr
