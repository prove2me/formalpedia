-- Prove2me | solution 1 for CrystallinePoints.Pd.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:24:27.196746+00:00
-- url     : https://prove2.me/submissions/8836ecc3-b477-4d19-9993-a10dd99a2a0f

import Mathlib
import Definitions.hex_3f.hex_05.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_H1OnPointsEqZeroOfIsIso
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeTangentEqOfCrystallineValuesEq
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_14.hex_f0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MemSupOfPullP
import Theorems.hex_b3.hex_4b.Thm_CrystallinePoints_Pd_pull_Ec
import Theorems.hex_6c.hex_7f.Thm_CrystallinePoints_Pd_Ec_one
import Theorems.hex_4f.hex_96.Thm_CrystallinePoints_Pd_Ec_red
import Theorems.hex_fb.hex_30.Thm_Formalism_L2_Col_Occurs_eq_one
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1f.hex_de.Thm_GlobalTheory_AbDual_IsDual_eq_one
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_AbDual_pull_evc
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7a.hex_f4.Thm_GlobalTheory_ArcQ_NormalForm_isTangent_iff
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_15.hex_88.Thm_GlobalTheory_IsFreeAction_eq_one
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_66.hex_a8.Thm_GlobalTheory_KS_SquareField_isTangent_iff
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b0.hex_e6.Thm_GlobalTheory_PowLie_isTangent_iff
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_83.hex_8c.Thm_GlobalTheory_SW_Base_cls_eq_iff
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_af.hex_ba.Thm_GlobalTheory_ThetaFn_IsPullConst_eq_one
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_8a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isTangent_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.AbLaw GlobalTheory.GrpTangent TensorProduct
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R]
variable {E : ETy} (hE : IsE @E) {A B : Over (Sp R)} [GrpObj A] [GrpObj B]
variable {P : LB (A ⊗ B).left} (hP : IsDual A B P)
  (hadd : ∀ {M : LB (A ⊗ epsR R).left} (hM : M.IsLB),
    (∀ (Y : Over (Sp R)) (t : Y ⟶ epsR R), evc hM (1 : Y ⟶ A) t = 0) →
    (∀ (Y : Over (Sp R)) (a : Y ⟶ A) (t : Y ⟶ epsR R), t.left = Y.hom ≫ GlobalTheory.DeRham.epsRed R → evc hM a t = 0) →
    IsAdditive M)
include hE hP hadd
namespace CrystallinePoints.Pd
theorem _root_.solution (c : H1OnPoints (A.hom ≫ 𝟙 _)) : ∃ x : epsR R ⟶ B, IsTangent x ∧
    ∀ (Y : Over (Sp R)) (a : Y ⟶ A) (t : Y ⟶ epsR R), evc hP.isLB a (t ≫ x) = Ec E c a t := by
  obtain ⟨M, hM, eM⟩ := cls_surj (Ec E c (fst A (epsR R)) (snd A (epsR R)))
  have k : ∀ (Y : Over (Sp R)) (a : Y ⟶ A) (t : Y ⟶ epsR R), evc hM a t = Ec E c a t := fun Y a t ↦ by
    rw [evc, eM, pull_Ec hE, lift_fst, lift_snd]
  obtain ⟨x, hx, -⟩ := hP.univ _ M hM (hadd hM (fun Y t ↦ (k Y _ t).trans (Ec_one hE c t))
    fun Y a t ht ↦ (k Y a t).trans (Ec_red hE c a t ht))
  have e : cls M hM = evc hP.isLB (fst A _) (snd A _ ≫ x) := (cls_eq_iff hM (pull_isLB hP.isLB _)).2 hx
  have k' : ∀ (Y : Over (Sp R)) (a : Y ⟶ A) (t : Y ⟶ epsR R), evc hP.isLB a (t ≫ x) = Ec E c a t := fun Y a t ↦ by
    rw [← k, evc, evc, e, pull_evc, lift_fst, lift_snd_assoc, evc]
  refine ⟨x, (isTangent_iff x).2 (hP.eq_one _ ((triv_ev_iff hP.isLB _ _).2 ?_)), k'⟩
  rw [← Category.assoc, k']
  refine Ec_red hE c _ _ ?_
  rw [Over.comp_left, ← Over.w (snd A (𝟙_ (Over (Sp R))))]
  exact congrArg (· ≫ GlobalTheory.DeRham.epsRed R) (Category.comp_id _).symm
end CrystallinePoints.Pd
