-- Prove2me | solution 1 for GlobalTheory.Mum.InvTheta.gw_comp_of_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:21:44.460741+00:00
-- url     : https://prove2.me/submissions/7af7e733-def0-427c-b768-627349a4e225

import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfSval
import Definitions.hex_59.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNonzeroOfExpansionModMaximalIdeal
import Definitions.hex_3a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpandsAtOfAdmissibleBase
import Definitions.hex_df.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionUniformisationOfTraitUnif
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_91.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroClosedFibre
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_de.hex_ab.Thm_GlobalTheory_AbelianLocusNormalisation_exists_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_8f.Thm_GlobalTheory_ExpansionTotal_globalFns
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_16.hex_5f.Thm_GlobalTheory_LabTrans_exists_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_7f.hex_cd.Thm_GlobalTheory_SemiRigid_globalFns
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_e2.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_unique_of_rig
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.InvTheta
open GlobalTheory.FamFieldPull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
namespace GlobalTheory.Mum.InvTheta
theorem _root_.solution {S S' S'' : Scheme.{0}} {A : Over S} {A' : Over S'} {A'' : Over S''} [GrpObj A]
    [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'] [GrpObj A''] [IsCommMonObj A''] (hA : IsAbelianScheme A'')
    {M : LB A.left} {M' : LB A'.left} {M'' : LB A''.left} (hM : M.IsLB) (hM' : M'.IsLB) (hM'' : M''.IsLB)
    {b : A'.left ⟶ A.left} {c : A''.left ⟶ A'.left} {d : A''.left ⟶ A.left} (hd : c ≫ b = d)
    {e : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S)).left} {e' : (𝟙_ (Over S'')).left ⟶ (𝟙_ (Over S')).left}
    {e'' : (𝟙_ (Over S'')).left ⟶ (𝟙_ (Over S)).left} (hee : e' ≫ e = e'')
    (he : eSec A' ≫ b = e ≫ eSec A) (he' : eSec A'' ≫ c = e' ≫ eSec A') (he'' : eSec A'' ≫ d = e'' ≫ eSec A)
    {w : LB.Iso M' (M.pull b)} {w' : LB.Iso M'' (M'.pull c)} {w'' : LB.Iso M'' (M.pull d)}
    (g : w.IsGen) (g' : w'.IsGen) (g'' : w''.IsGen)
    {t : LB.Gen (M.pull (eSec A))} {t' : LB.Gen (M'.pull (eSec A'))} {t'' : LB.Gen (M''.pull (eSec A''))}
    (m : LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec A') (fun _ => 1)) t' (rigPullOf b e he M t))
    (m' : LB.Gen.Maps (LB.linCombIso w' (K := PUnit) (fun _ => eSec A'') (fun _ => 1)) t'' (rigPullOf c e' he' M' t'))
    (m'' : LB.Gen.Maps (LB.linCombIso w'' (K := PUnit) (fun _ => eSec A'') (fun _ => 1)) t'' (rigPullOf d e'' he'' M t))
    (Z : Scheme.{0}) (r : Z ⟶ A''.left) (z : Z) (j : M.ι) (i : M'.ι) (k : M''.ι) (hj : d (r z) ∈ M.U j)
    (hi : c (r z) ∈ M'.U i) (hk : r z ∈ M''.U k) : gw w'' r z j k = gw w (r ≫ c) z j i * gw w' r z i k := by
  subst hd hee
  have pg := (isGen_iff _).1 g
  have pg' := (isGen_iff _).1 g'
  obtain ⟨v, T⟩ := exists_comp hM' w w' pg pg' hM hM''
  have p := (maps_iff w _ (fun _ => eSec A) _ t' t e _ (rigPull_le b e he M) (fun _ => rfl)).1 m
  have p' := (maps_iff w' _ (fun _ => eSec A') _ t'' t' e' _ (rigPull_le c e' he' M') (fun _ => rfl)).1 m'
  have q := T.pmaps_comp hM' (fun _ => he') p p'
  have mv := (maps_iff v _ (fun _ => eSec A) _ t'' t (e' ≫ e) (rigPullOf (c ≫ b) (e' ≫ e) he'' M t)
    (rigPull_le (c ≫ b) (e' ≫ e) he'' M) (fun _ => rfl)).2 q
  obtain rfl : v = w'' := iso_unique_of_rig GlobalTheory.abelianSchemeLaws_all.1.globalFns A'' hA hM'' hM
    ((isGen_iff _).2 (T.pgen_comp hM' pg pg')) g'' mv m''
  exact T Z r z j i k hj hi hk
end GlobalTheory.Mum.InvTheta
