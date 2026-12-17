-- Prove2me | solution 1 for GlobalTheory.HeatConn.IsFibre.T_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:11:52.235742+00:00
-- url     : https://prove2.me/submissions/ceb240ee-9f0d-47fb-8ff7-e39e1c3501c1

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnK
import Definitions.hex_db.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartConst
import Definitions.hex_14.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRaynaudTorusWeightFunctionInvariantField
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_10.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkDerField
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_FramePull_gs_one
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_94.hex_3e.Thm_GlobalTheory_KS_DlogPol_gs_one
import Theorems.hex_9e.hex_b7.Thm_GlobalTheory_KS_DlogPol_gs_pbT
import Theorems.hex_73.hex_74.Thm_GlobalTheory_KS_DlogPol_gs_rsT
import Theorems.hex_17.hex_2d.Thm_GlobalTheory_KS_DlogPol_gs_sub
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_3a.hex_bd.Thm_GlobalTheory_LaurentConst_hom_ext
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_LinDescent_gs_sub
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_72.hex_c4.Thm_GlobalTheory_PushInv_gs_sub
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_c9.hex_ff.Thm_GlobalTheory_RankBundle_gs_one
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_32.hex_ca.Thm_GlobalTheory_RigidLinearisation_gs_one
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_SectionKernel_gs_sub
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_fa.hex_9a.Thm_GlobalTheory_ZM_RepMap_gs_one
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeatConn
open GlobalTheory.KS.DlogPol (gs_rsT gs_pbT gs_one gs_sub)
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} (Y : Ray oa) {n : ℕ} {dd : Fin n → Fld Y.H.left} {D : R → R} (h : Heat Y.H Y.q.left Q.P.L dd D)
  {K : Type} [Field K]
variable (ν : R) {A₀ : Over (Sp K)} (m₀ : A₀.left ⟶ Q.P.A.left) (V : h.J → Q.P.A.left.Opens)
  (ed : ∀ W : Q.P.A.left.Opens, Γ(Q.P.A.left, W) → Γ(A₀.left, m₀ ⁻¹ᵁ W)) (pb : ∀ i, Γ(A₀.left, m₀ ⁻¹ᵁ V i))
variable {Y h ν m₀} {φ : R →+* K} {e : ℕ} [GrpObj A₀] (hF : IsFibre Y h φ e ν A₀ m₀)
include hF
namespace GlobalTheory.HeatConn
namespace IsFibre
theorem _root_.solution {α : Q.X} {T : A₀.left ⟶ A₀.left} (h₁ : T ≫ m₀ = m₀ ≫ Q.famφB α 0) (h₂ : T ≫ A₀.hom = A₀.hom) :
    T = 𝟙 _ :=
  hF.pull.1.hom_ext (h₁.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    (h₂.trans (Category.id_comp _).symm)
end IsFibre
end GlobalTheory.HeatConn
