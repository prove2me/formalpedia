-- Prove2me | solution 1 for GlobalTheory.Mum.Spread.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:59.37205+00:00
-- url     : https://prove2.me/submissions/90cb22ed-8107-45fd-85c4-c3740797ec33

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_a5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPicardGlueFiniteDisjointCover
import Definitions.hex_9e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechLineBundleAmbientOfOpenImmersion
import Definitions.hex_4a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundlePullOfIsLineBundleOnOpen
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_e6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslatesCoverSemiAbelianStatement
import Definitions.hex_4b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleExtensionTranslateOpenStatement
import Definitions.hex_5f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIntegralOpen
import Theorems.hex_87.hex_93.Thm_GlobalTheory_Mum_Spread_coc_along
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_03.hex_76.Thm_GlobalTheory_AddFib_exists_chart
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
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
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Spread
open GlobalTheory.CechPic GlobalTheory.PicGlue GlobalTheory.GenericExtend
namespace GlobalTheory.Mum.Spread
theorem _root_.solution {Q P : Scheme.{0}} {J : Q ⟶ P} {N N' : LB P} {L : LB Q} (hL : L.IsLB) {V V' : P.Opens}
    (hN : IsOn V N) (hN' : IsOn V' N')
    {t : ∀ (k : N.ι) (l : L.ι), Γ(Q, J ⁻¹ᵁ N.U k ⊓ L.U l)ˣ} (ht : LocIso J N L t)
    {t' : ∀ (k : N'.ι) (l : L.ι), Γ(Q, J ⁻¹ᵁ N'.U k ⊓ L.U l)ˣ} (ht' : LocIso J N' L t') (k : N.ι) (k' : N'.ι) :
    ∃ τ : Γ(Q, J ⁻¹ᵁ (N.U k ⊓ N'.U k'))ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Q) (z : Z) (l : L.ι), J (r z) ∈ N.U k →
      J (r z) ∈ N'.U k' → r z ∈ L.U l → gm r z _ τ = gm r z _ (t k l) * (gm r z _ (t' k' l))⁻¹ := by
  have l₁ : ∀ l, J ⁻¹ᵁ (N.U k ⊓ N'.U k') ⊓ L.U l ≤ J ⁻¹ᵁ N.U k ⊓ L.U l := fun l q hq ↦ ⟨hq.1.1, hq.2⟩
  have l₂ : ∀ l, J ⁻¹ᵁ (N.U k ⊓ N'.U k') ⊓ L.U l ≤ J ⁻¹ᵁ N'.U k' ⊓ L.U l := fun l q hq ↦ ⟨hq.1.2, hq.2⟩
  have val : ∀ (Z : Scheme.{0}) (r : Z ⟶ Q) (z : Z) (l : L.ι), r z ∈ J ⁻¹ᵁ (N.U k ⊓ N'.U k') ⊓ L.U l →
      gm r z _ (res (l₁ l) (t k l) * (res (l₂ l) (t' k' l))⁻¹) = gm r z _ (t k l) * (gm r z _ (t' k' l))⁻¹ :=
    fun Z r z l h ↦ by rw [map_mul, map_inv, gm_res r z _ h, gm_res r z _ h]
  obtain ⟨τ, hτ⟩ := glue_unit (J ⁻¹ᵁ (N.U k ⊓ N'.U k')) (fun l ↦ J ⁻¹ᵁ (N.U k ⊓ N'.U k') ⊓ L.U l)
    (fun _ ↦ inf_le_left) (fun q hq ↦ by
      obtain ⟨l, hl⟩ := exists_chart hL q
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨l, hq, hl⟩)
    (fun l ↦ res (l₁ l) (t k l) * (res (l₂ l) (t' k' l))⁻¹) fun l l' q hq ↦ by
      rw [val _ _ q l hq.1, val _ _ q l' hq.2]
      have a := ht _ (𝟙 Q) q k k l l' hq.1.1.1 hq.1.1.1 hq.1.2 hq.2.2
      have b := ht' _ (𝟙 Q) q k' k' l l' hq.1.1.2 hq.1.1.2 hq.1.2 hq.2.2
      rw [mul_eq_left.1 (coc_along hN (𝟙 Q ≫ J) q k k k hq.1.1.1 hq.1.1.1 hq.1.1.1), _root_.one_mul] at a
      rw [mul_eq_left.1 (coc_along hN' (𝟙 Q ≫ J) q k' k' k' hq.1.1.2 hq.1.1.2 hq.1.1.2), _root_.one_mul] at b
      rw [← a, ← b, mul_inv, _root_.mul_mul_mul_comm, mul_inv_cancel, _root_.mul_one]
  refine ⟨τ, fun Z r z l h h' hl ↦ ?_⟩
  have hm : r z ∈ J ⁻¹ᵁ (N.U k ⊓ N'.U k') ⊓ L.U l := ⟨⟨h, h'⟩, hl⟩
  rw [← val Z r z l hm, ← hτ l, gm_res r z _ hm]
end GlobalTheory.Mum.Spread
