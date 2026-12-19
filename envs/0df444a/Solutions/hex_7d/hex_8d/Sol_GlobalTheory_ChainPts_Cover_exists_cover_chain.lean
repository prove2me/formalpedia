-- Prove2me | solution 1 for GlobalTheory.ChainPts.Cover.exists_cover_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:32:45.524494+00:00
-- url     : https://prove2.me/submissions/f4ff97f8-8f66-422a-8cb9-fef6b5c2a50a

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelRootsOfUnityStatement
import Definitions.hex_56.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExistsStatement
import Definitions.hex_9a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMapStatement
import Definitions.hex_ec.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChainsStatement
import Definitions.hex_d7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundleStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPullbackStatement
import Definitions.hex_e0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelFramesBaseChangeStatement
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullbackStatement
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundleStatement
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelVectorBundleOfPresentationStatement
import Definitions.hex_53.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPStatement
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPDualStatement
import Definitions.hex_52.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainCoverOfHyp
import Theorems.hex_e4.hex_31.Thm_GlobalTheory_ChainPts_Cover_isQuasicoherent_coker
import Theorems.hex_91.hex_86.Thm_GlobalTheory_ChainPts_Cover_exists_chain
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_dd.hex_16.Thm_GlobalTheory_ChainPts_IsEqLat_pull
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_ChainPts_IsExtA_of_iso
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_FlagChain_exists_chain
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_31.hex_f2.Thm_GlobalTheory_FrobFilt_NoEmb_of_iso
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_ea.hex_ab.Thm_GlobalTheory_LocFreeQuot_of_iso
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_71.hex_4d.Thm_GlobalTheory_T_exists_model_kernel_vector_bundle
import Theorems.hex_72.hex_7c.Thm_GlobalTheory_T_local_model_frames_base_change
import Theorems.hex_09.hex_6f.Thm_GlobalTheory_T_prechain_pullback
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Cover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} [Fact p.Prime] {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [CharP (ResidueField O) p] {B : Vert.Model O} {h : B.X ⟶ Z.X} {r o : ℕ} {x x' : Fin r → Letter Dw}
  {Lie Om : AM B (𝓞 E)} {sL : ∀ a : Fin Z.m, Fin r → Γ(Lie.V, h ⁻¹ᵁ (Z.U a).1)}
  {sO : ∀ a : Fin Z.m, Fin r → Γ(Om.V, h ⁻¹ᵁ (Z.U a).1)} {π : Γ(B.X, ⊤)}
namespace GlobalTheory.ChainPts.Cover
theorem _root_.solution (hB : GlobalTheory.IsNormalScheme B.X) (hL : IsEqLat Z h x false Lie sL) (hO : IsEqLat Z h x' true Om sO)
    (P : PreChain p o Lie Om π) (hJ : PtJ Z h x hL.2.2.1.frame π P.j.hom) (hR : PtR Z h x' hO.2.2.1.frame P.ρ.hom) :
    ∃ (B' : Vert.Model O) (g : Vert.Model.Hom B' B) (Q : EqChain p B' (𝓞 E) o), GlobalTheory.IsNormalScheme B'.X ∧ g.relDim = 0 ∧
      IsEqLatPres Z (g.f ≫ h) x false Q.lw ∧ IsEqLatPres Z (g.f ≫ h) x' true Q.oo := by
  obtain ⟨B', g, hB', hg, hK⟩ := GlobalTheory.T.exists_model_kernel_vector_bundle _ p B _ _ _ P.ρ.hom hB hO.2.1 (isQuasicoherent_coker P hL.2.1) (epi_ρ P)
    (isZero_coker P)
  obtain ⟨P', e, e', he, he'⟩ := GlobalTheory.T.prechain_pullback _ p B B' g _ o _ _ _ P
  have hL' := hL.pull g.f
  have hO' := hO.pull g.f
  have hJ' := (GlobalTheory.T.local_model_frames_base_change Z g.f h x Lie.V _ sL hL.2.2.1.frame hL'.2.2.1.frame P.j.hom _ P'.j.hom e hL.2.1 he).1 _ hJ
  have hR' := (GlobalTheory.T.local_model_frames_base_change Z g.f h x' Om.V _ sO hO.2.2.1.frame hO'.2.2.1.frame P.ρ.hom _ P'.ρ.hom e' hO.2.1 he').2 hR
  have vbK : GlobalTheory.VB.IsVB (kernel P'.ρ.hom) r :=
    (hK.of_iso (kernelIsoOfEq he'.symm)).of_iso (kernelCompMono P'.ρ.hom e'.hom)
  obtain ⟨Q, hQ⟩ := exists_chain hL' hO' P' hJ' hR' vbK
  exact ⟨B', g, Q, hB', hg, hQ⟩
end GlobalTheory.ChainPts.Cover
