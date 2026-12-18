-- Prove2me | solution 1 for GlobalTheory.LocFreeProj.locFreeMod_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:33:47.962587+00:00
-- url     : https://prove2.me/submissions/80b429e6-5153-4984-b411-38629a66d86d

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_98.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulHomEqZeroOfCover
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_b4.hex_81.Thm_GlobalTheory_LocFreeQuot_appTop_idl
import Theorems.hex_a2.hex_bb.Thm_GlobalTheory_LocFreeQuot_nonempty_iso_pushforward
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_LocFreeQuot_nonempty_pullback_pushforward
import Theorems.hex_93.hex_e5.Thm_GlobalTheory_LocFreeQuot_nonempty_pullback_quot
import Theorems.hex_11.hex_5e.Thm_GlobalTheory_LocFreeQuot_smulHom_quot
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_01.hex_43.Thm_GlobalTheory_QCoh_support_eq_empty_iff
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_94.hex_5d.Thm_GlobalTheory_SS_OrdProd_InSpan_quot
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_VB_isFrame_freeFrame
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts GlobalTheory.LocFreeQuot
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocFreeProj
variable {X : Scheme.{0}}
namespace GlobalTheory.LocFreeProj
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] (g : Γ(X, ⊤)) (hk : smulHom F g = 0)
    (hf : ∀ z : (idl g).subscheme, ∃ (W : (idl g).subscheme.Opens) (n : ℕ)
      (e : Fin n → Γ((Scheme.Modules.pullback (idl g).subschemeι).obj F, W)), z ∈ W ∧ VB.IsFrame e) :
    LocFreeMod g F := by
  obtain ⟨e₁⟩ := nonempty_iso_pushforward g F hk
  let ι := (idl g).subschemeι
  have key (x : X) (U : X.Opens) (r : ℕ) (hx : x ∈ U) (T : Scheme.{0}) (j : T ⟶ (idl g).subscheme)
      [IsOpenImmersion j] (hj : ι ⁻¹ᵁ U ≤ j.opensRange)
      (e : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback ι).obj F) ≅
        (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback ι).obj (quot r g))) :
      ∃ (U : X.Opens) (r : ℕ), x ∈ U ∧ Nonempty ((Scheme.Modules.pullback U.ι).obj F ≅
        (Scheme.Modules.pullback U.ι).obj (quot r g)) := by
    obtain ⟨e₂⟩ := nonempty_iso_pushforward g (quot r g) (smulHom_quot r g)
    obtain ⟨e₃⟩ := nonempty_pullback_pushforward ι j U hj e
    exact ⟨U, r, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e₁ ≪≫ e₃ ≪≫
      ((Scheme.Modules.pullback U.ι).mapIso e₂).symm⟩⟩
  have hfree (r : ℕ) : Nonempty ((Scheme.Modules.pullback ι).obj (quot r g) ≅ freeModule _ (Fin r)) := by
    obtain ⟨e⟩ := nonempty_pullback_quot ι r g 0 (appTop_idl g)
    exact ⟨e ≪≫ cokernelIsoOfEq (smulHom_zero _) ≪≫ cokernelZeroIsoTarget⟩
  intro x
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨V, n, s, hzV, hs⟩ := hf z
    have e₄ := hs.restrictIso ((VB.isFrame_freeFrame _ (Fin n)).res le_top) V.ι V.opensRange_ι.le
    obtain ⟨e₅⟩ := hfree n
    obtain ⟨W, hW, hWe⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.1 V.ι.opensRange.isOpen
    refine key _ ⟨W, hW⟩ n ?_ _ V.ι hWe.le ?_
    · have : z ∈ ι ⁻¹' W := by
        rw [hWe]
        exact ⟨⟨z, hzV⟩, rfl⟩
      exact this
    · exact ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app _).symm ≪≫ e₄ ≪≫
        (Scheme.Modules.restrictFunctor V.ι).mapIso e₅.symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _
  · have hz (G : (⊥ : (idl g).subscheme.Opens).toScheme.Modules) : IsZero G :=
      support_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun y _ => y.2)
    refine key x ⟨(Set.range ι)ᶜ, ι.isClosedEmbedding.isClosed_range.isOpen_compl⟩ 0 hx _
      (⊥ : (idl g).subscheme.Opens).ι (fun y hy => (hy ⟨y, rfl⟩).elim) ((hz _).iso (hz _))
end GlobalTheory.LocFreeProj
