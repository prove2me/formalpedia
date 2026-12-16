-- Prove2me | solution 1 for GlobalTheory.Poinc.Tors.AnyField.point_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:47:11.438433+00:00
-- url     : https://prove2.me/submissions/1108b051-76ee-4729-ac32-3cd917a66319

import Mathlib
import Definitions.hex_d5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPair
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFConvOfCrossAny
import Definitions.hex_aa.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExhaustOfLabels
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_73.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QkToAkULevelField
import Theorems.hex_6f.hex_98.Thm_GlobalTheory_Poinc_Tors_AnyField_sumF_field
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_CoordSep_exists_frame
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_Ex_ThetaSeries_exists_frame
import Theorems.hex_10.hex_8e.Thm_GlobalTheory_InducingAut_exists_frame
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_b1.hex_83.Thm_GlobalTheory_PeriodOnto_exists_frame
import Theorems.hex_7b.hex_c2.Thm_GlobalTheory_PowUnif_exists_frame
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_PrimSec_cst_eq
import Theorems.hex_55.hex_cf.Thm_GlobalTheory_Reg_VecComb_exists_frame
import Theorems.hex_a0.hex_db.Thm_GlobalTheory_SaturatedSections_cst_eq
import Theorems.hex_74.hex_7d.Thm_GlobalTheory_SectionKernel_cst_eq
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_UT_CoefPhi_exists_frame
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_UT_MixedConv_exists_frame
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_1b.hex_c5.Thm_GlobalTheory_UT_ProdConv_alg_prod
import Theorems.hex_ed.hex_8a.Thm_GlobalTheory_UT_ProdConv_alg_term
import Theorems.hex_1b.hex_f5.Thm_GlobalTheory_UT_ProdConv_constVal_TF
import Theorems.hex_59.hex_2d.Thm_GlobalTheory_UT_ProdConv_exists_frame
import Theorems.hex_2e.hex_b4.Thm_GlobalTheory_UT_ProdConv_exists_isProd
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_fa.hex_94.Thm_GlobalTheory_ZH_IotaShift_exists_frame
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fc.hex_52.Thm_GlobalTheory_ZH_RatModel_Lat_exists_frame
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.AnyField
open GlobalTheory.TorsionAnyChar
open GlobalTheory.FieldBaseChange GlobalTheory.UT.ProdConv
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.Poinc.Tors.AnyField
theorem _root_.solution (hL : LL) (hR : AdmBase R I) {k l m : ℕ} (r : R) {σ : H0 U.LG.L k}
    {σ' : H0 U.LG.L l} {σ'' : H0 U.LG.L m} (hm : m = k + l)
    {f : ∀ α, D.toPre.SecB k α} {f' : ∀ α, D.toPre.SecB l α} {f'' : ∀ α, D.toPre.SecB m α}
    (h : ∀ e, U.ExpandsAt e k σ f) (h' : ∀ e, U.ExpandsAt e l σ' f') (h'' : ∀ e, U.ExpandsAt e m σ'' f'')
    (hσ : ∀ (Z : Scheme.{0}) (q : Z ⟶ G.left) (z : Z) (j), q z ∈ U.LG.L.U j →
      sv U m σ'' q z j = constVal (q ≫ G.hom) z r * (sv U k σ q z j * sv U l σ' q z j))
    (g : GtPtF D.toPre F) {w : Frm D.toPre F k g.b} {w' : Frm D.toPre F l g.b} {w'' : Frm D.toPre F m g.b}
    (hw : w''.IsGen) (hww : ∀ z J, Good D.toPre.P.L z J → val w'' (𝟙 _) z J = val w (𝟙 _) z J * val w' (𝟙 _) z J)
    {x x' : D.toPre.X → F} (hx : ∀ χ, IsTerm g w (f χ) (x χ)) (hx' : ∀ χ, IsTerm g w' (f' χ) (x' χ))
    (α : D.toPre.X) {x'' : F} (hx'' : IsTerm g w'' (f'' α) x'') :
    SumF I F (fun χ => algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r) * (x χ * x' (α - χ))) x'' := by
  subst hm
  choose p hp using fun α β => exists_isProd r k l (add_sub_cancel β α) (f β) (f' (α - β))
  obtain ⟨τ, hτ, vτ⟩ := exists_frame g hw α
  refine sumF_field hL R I hR D F (Fin 4) (D.toPre.famφB α) (DegPre.famε (k + l)) D.toPre.X (p α) (f'' α)
    (fun e => level U e r rfl (h e) (h' e) (h'' e) hσ p hp α) g.b τ hτ _ _ fun z J hJ => ⟨fun χ => ?_, ?_⟩
  · have b := gt_mul (𝟙 (TF (R := R) F)) hJ g χ (α - χ)
    rw [add_sub_cancel, Category.id_comp, Over.id_left] at b
    rw [hp α χ _ g.b z J hJ, vτ z J hJ, constVal_TF, hww z J hJ, CoefBasic.cst_eq z (_ * _), map_mul, map_mul,
      ← CoefBasic.cst_eq, ← CoefBasic.cst_eq, ← CoefBasic.cst_eq]
    exact alg_prod _ (hx χ z J hJ) (hx' (α - χ) z J hJ) b
  · rw [vτ z J hJ]
    exact alg_term (hx'' z J hJ)
end GlobalTheory.Poinc.Tors.AnyField
