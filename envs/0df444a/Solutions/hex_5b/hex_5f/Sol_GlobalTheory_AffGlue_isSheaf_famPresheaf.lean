-- Prove2me | solution 1 for GlobalTheory.AffGlue.isSheaf_famPresheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:18:08.895558+00:00
-- url     : https://prove2.me/submissions/fe668a80-8ea1-4c71-a908-e0dcdf4cf155

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEquivResM
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_95.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Pullback1MemHodgeFiltration
import Definitions.hex_e5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineGlueSeparatedStatement
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineCoverSectionsGlueStatement
import Definitions.hex_d5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearLiftBijectiveLocalizationStatement
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOfBijectiveLiftSemi
import Theorems.hex_e6.hex_fd.Thm_GlobalTheory_AffGlue_sep
import Theorems.hex_6b.hex_68.Thm_GlobalTheory_AffGlue_glue
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_14.hex_8a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_uniq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_18.hex_4f.Thm_GlobalTheory_ChartCmp_Coord_uniq
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_GenericFreeness_HasBasisAway_iSup
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_85.hex_43.Thm_GlobalTheory_KS_EpsBundle_uniq
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_ZM_SegreCoord_uniq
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
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.Cris GlobalTheory.AffGlue
open GlobalTheory GlobalTheory.AffGlue
variable {T : Scheme.{0}}
namespace GlobalTheory.AffGlue
theorem _root_.solution (D : Data T) : (famPresheaf D).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ U sf hsf
  let s : ∀ k, fam D (U k) := sf
  have key : ∀ (k l : κ) (O : T.Opens) (hO : IsAffineOpen O) (hk : O ≤ U k) (hl : O ≤ U l),
      (s k).1 ⟨O, hO, hk⟩ = (s l).1 ⟨O, hO, hl⟩ := fun k l O hO hk hl =>
    congrFun (congrArg Subtype.val (hsf k l)) ⟨O, hO, le_inf hk hl⟩
  have cov : ∀ W : T.Opens, W ≤ iSup U → W ≤ ⨆ p : Σ k, AffIn (W ⊓ U k), p.2.1 := by
    intro W hW x hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (hW hx)
    obtain ⟨O, hO, hxO, hOW⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 T.isBasis_affineOpens)
      (show x ∈ W ⊓ U k from ⟨hx, hk⟩)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨k, O, hO, hOW⟩, hxO⟩
  have hle : ∀ (W : T.Opens) (p : Σ k, AffIn (W ⊓ U k)), p.2.1 ≤ W :=
    fun W p => p.2.2.2.trans inf_le_left
  have hleU : ∀ (W : T.Opens) (p : Σ k, AffIn (W ⊓ U k)), p.2.1 ≤ U p.1 :=
    fun W p => p.2.2.2.trans inf_le_right
  let val : ∀ (W : T.Opens) (p : Σ k, AffIn (W ⊓ U k)), D.M p.2.1 p.2.2.1 :=
    fun W p => (s p.1).1 ⟨p.2.1, p.2.2.1, hleU W p⟩
  have compat : ∀ (W : T.Opens) (p q : Σ k, AffIn (W ⊓ U k)) (O : T.Opens) (hO : IsAffineOpen O)
      (hp : O ≤ p.2.1) (hq : O ≤ q.2.1),
      D.ρ p.2.2.1 hO hp (val W p) = D.ρ q.2.2.1 hO hq (val W q) := by
    intro W p q O hO hp hq
    rw [fam_rel D (s p.1) ⟨p.2.1, p.2.2.1, hleU W p⟩ ⟨O, hO, hp.trans (hleU W p)⟩ hp,
      fam_rel D (s q.1) ⟨q.2.1, q.2.2.1, hleU W q⟩ ⟨O, hO, hq.trans (hleU W q)⟩ hq]
    exact key p.1 q.1 O hO (hp.trans (hleU W p)) (hq.trans (hleU W q))
  have ex : ∀ (W : T.Opens) (hW : IsAffineOpen W) (_ : W ≤ iSup U), ∃ x : D.M W hW,
      ∀ p : Σ k, AffIn (W ⊓ U k), D.ρ hW p.2.2.1 (hle W p) x = val W p := by
    intro W hW hWU
    exact glue D hW (fun p : Σ k, AffIn (W ⊓ U k) => p.2.1) (fun p => p.2.2.1) (hle W) (cov W hWU)
      (val W) (compat W)
  choose x hx using ex
  have uniq : ∀ (W : T.Opens) (hW : IsAffineOpen W) (_ : W ≤ iSup U) (y z : D.M W hW),
      (∀ p : Σ k, AffIn (W ⊓ U k), D.ρ hW p.2.2.1 (hle W p) y = D.ρ hW p.2.2.1 (hle W p) z) →
        y = z := by
    intro W hW hWU y z h
    rw [← sub_eq_zero]
    exact sep D hW (fun p : Σ k, AffIn (W ⊓ U k) => p.2.1) (fun p => p.2.2.1) (hle W) (cov W hWU) _
      (fun p => by rw [map_sub, h, sub_self])
  let t : fam D (iSup U) := ⟨fun W => x W.1 W.2.1 W.2.2, fun W W' h => by
    apply uniq W'.1 W'.2.1 W'.2.2
    intro p
    rw [D.ρ_ρ, hx]
    exact hx W.1 W.2.1 W.2.2 ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.trans (inf_le_inf_right _ h)⟩⟩
  refine ⟨t, fun k => ?_, fun y hy => ?_⟩
  · apply Subtype.ext
    funext O
    have := hx O.1 O.2.1 (O.2.2.trans (le_iSup U k)) ⟨k, O.1, O.2.1, le_inf le_rfl O.2.2⟩
    rw [D.ρ_self] at this
    exact this
  · have hy' : ∀ k (O : AffIn (U k)), (show fam D (iSup U) from y).1 ⟨O.1, O.2.1, O.2.2.trans (le_iSup U k)⟩ =
        (s k).1 O := fun k O => congrFun (congrArg Subtype.val (hy k)) O
    apply Subtype.ext
    funext W
    apply uniq W.1 W.2.1 W.2.2
    intro p
    rw [fam_rel D (show fam D (iSup U) from y) W ⟨p.2.1, p.2.2.1, (hle W.1 p).trans W.2.2⟩ (hle W.1 p), hx]
    exact hy' p.1 ⟨p.2.1, p.2.2.1, hleU W.1 p⟩
end GlobalTheory.AffGlue
