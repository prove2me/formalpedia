-- Prove2me | solution 1 for GlobalTheory.OmegaHT.exists_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:42:16.869332+00:00
-- url     : https://prove2.me/submissions/2e4faccd-e9b4-4afa-b64c-7b9b0eb4c3c9

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLatLie
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZero
import Definitions.hex_97.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScaling
import Definitions.hex_24.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelation
import Definitions.hex_04.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamLatticeTangentCombination
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeTangentCombination
import Definitions.hex_95.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulTmul
import Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatDRSubsetLatHT
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_2a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatementStatement
import Definitions.hex_f7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatementStatement
import Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGeneratedOfRingStatement
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatementStatement
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatementStatement
import Definitions.hex_b8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatementStatement
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGlueStatementStatement
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBundleOfLinkSpanGlueStatement
import Definitions.hex_59.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatementStatement
import Definitions.hex_fc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatementStatement
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelWithPresentation
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_70.hex_53.Thm_GlobalTheory_FlagEmb_LeftInv_change
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.OmegaHT
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.OmegaHT
theorem _root_.solution (h6 : ExtSt) {X : Scheme.{0}} [IsIntegral X] {F : X.Modules} {r : ℕ} (hF : GlobalTheory.VB.IsVB F r) {J : Type}
    {A : J → X.Opens} {s : ∀ a, Fin r → Γ(F, A a)} (hs : ∀ a, GlobalTheory.VB.IsFrame (s a)) {a₀ : J} (hη : genericPoint X ∈ A a₀)
    {Λ : Type} [CommRing Λ] (lam : ∀ a, Fin r → Λ →+* Γ(X, A a))
    (hex : ∀ c, ∃ φ : F ⟶ F, ∀ a i, φ.app _ (s a i) = lam a i c • s a i) :
    ∃ ρ : Λ →* End F, (∀ c d, (ρ (c + d) : F ⟶ F) = (ρ c : F ⟶ F) + (ρ d : F ⟶ F)) ∧
      ∀ c a i, (ρ c : F ⟶ F).app _ (s a i) = lam a i c • s a i := by
  choose φ hφ using hex
  refine ⟨⟨⟨φ, ?_⟩, fun c d => ?_⟩, fun c d => ?_, hφ⟩
  · refine h6 X F F r r _ (s a₀) _ _ hη (hs a₀) hF fun i => ?_
    rw [hφ, map_one, one_smul]
    rfl
  · refine h6 X F F r r _ (s a₀) _ _ hη (hs a₀) hF fun i => ?_
    change _ = (φ c).app _ ((φ d).app _ (s a₀ i))
    rw [hφ, hφ, (φ c).app_smul, hφ, smul_smul, map_mul, mul_comm]
  · refine h6 X F F r r _ (s a₀) _ _ hη (hs a₀) hF fun i => ?_
    change (φ (c + d)).app _ (s a₀ i) = (φ c).app _ (s a₀ i) + (φ d).app _ (s a₀ i)
    rw [hφ, hφ, hφ, map_add, add_smul]
end GlobalTheory.OmegaHT
