-- Prove2me | solution 1 for GlobalTheory.SelfDualSpread.exists_generic_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:48:26.86868+00:00
-- url     : https://prove2.me/submissions/2f6f4e8d-dd9d-4348-8d37-208101d8337b

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_a8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualOfIsPerfectOfAdditive
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualOfIso
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianExtensionOverNormalBase
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_22.hex_f7.Thm_GlobalTheory_AbDual_IsDual_isIso_of_cls
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_0c.hex_83.Thm_GlobalTheory_AbDual_isAdditive_iff
import Theorems.hex_32.hex_6a.Thm_GlobalTheory_AbDual_isPerfect_lam
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_3b.hex_27.Thm_GlobalTheory_AlgGroupAdic_exists_hom
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_BirigidLift_exists_hom
import Theorems.hex_bd.hex_d4.Thm_GlobalTheory_BirigidLift_isAdditive_swap_iff
import Theorems.hex_4a.hex_b1.Thm_GlobalTheory_BundleForm_lam_comm
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_CharTransport_exists_hom
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_ChartPush_lam_comm
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_00.hex_c7.Thm_GlobalTheory_PerfectDual_isDual_of_isPerfect
import Theorems.hex_e5.hex_50.Thm_GlobalTheory_PowerTangent_cls_cube_two
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_e9.hex_b8.Thm_GlobalTheory_ThickIso_lam_comm
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.AbDatum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelfDualSpread
namespace GlobalTheory.SelfDualSpread
theorem _root_.solution (hD : GlobalTheory.Published.DualAbelianScheme) {K : Type} [Field K] (Q : Out.PolAV (Sp K))
    (hΛ : (abelian₂ Q.A Q.L).IsLB) {D : Over (Sp K)} [GrpObj D] {R : LB (Q.A ⊗ D).left} (hR : IsDual Q.A D R)
    (hR' : IsAdditive (swap R)) :
    ∃ x : Q.A ⟶ D, IsMonHom x ∧ IsIso x ∧ CechPic.cls (abelian₂ Q.A Q.L) hΛ = evc hR.isLB (fst Q.A Q.A) (snd Q.A Q.A ≫ x) := by
  have := Q.isAb.comm
  have e : ∀ (Y : Over (Sp K)) (a b : Y ⟶ Q.A), evc hΛ a b = CechPic.lam (CechPic.cls Q.L Q.isLB) a b := fun Y a b ↦ by
    rw [evc, show CechPic.cls _ hΛ = CechPic.lam (CechPic.cls Q.L Q.isLB) (fst Q.A Q.A) (snd Q.A Q.A) from
      CechPic.cls_cube_two Q.isLB _ _ hΛ, CechPic.pull_lam, lift_fst, lift_snd]
  have hd : IsDual Q.A Q.A (abelian₂ Q.A Q.L) := PerfectDual.isDual_of_isPerfect hD Q.A Q.A Q.isAb Q.isAb Q.smoothDim
    Q.smoothDim (isPerfect_lam Q.isLB Q.ktriv)
  have a₂ : IsAdditive (swap (abelian₂ Q.A Q.L)) := (BirigidLift.isAdditive_swap_iff hΛ).2 fun Y a b b' ↦ by
    rw [e, e, e, CechPic.lam_comm, CechPic.lam_comm _ a b, CechPic.lam_comm _ a b', ← e, ← e, ← e]
    exact (isAdditive_iff hΛ).1 hd.additive _ _ _ _
  obtain ⟨x, hx, ex⟩ := BirigidLift.exists_hom hR hR' hΛ hd.additive a₂
  exact ⟨x, hx, hd.isIso_of_cls hR ex, ex⟩
end GlobalTheory.SelfDualSpread
