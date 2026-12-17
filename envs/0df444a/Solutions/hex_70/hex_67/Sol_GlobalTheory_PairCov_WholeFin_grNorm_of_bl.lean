-- Prove2me | solution 1 for GlobalTheory.PairCov.WholeFin.grNorm_of_bl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:28.563875+00:00
-- url     : https://prove2.me/submissions/29a10d08-cb61-46a3-941a-2d7b8df5da8b

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrNormOfTri
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_b7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeHeight
import Theorems.hex_9e.hex_e6.Thm_GlobalTheory_PairCov_WholeFin_block_lt_iff
import Theorems.hex_4f.hex_1e.Thm_GlobalTheory_PairCov_WholeFin_blockTriangular_mulVec
import Theorems.hex_6d.hex_69.Thm_GlobalTheory_PairCov_WholeFin_isUnit_bl
import Theorems.hex_26.hex_e0.Thm_Formalism_L2_Pj_tanLinG
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_FlagEmb_comb_tan
import Theorems.hex_d8.hex_6b.Thm_GlobalTheory_FlagEmb_exists_comb
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_b1.hex_99.Thm_GlobalTheory_HTMap_comb_tan
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8d.hex_3d.Thm_GlobalTheory_IntAdeleComplete_exists_comb
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_InvertIdeal_exists_comb
import Theorems.hex_0c.hex_27.Thm_GlobalTheory_LineNorm_Chart_comb_tan
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_7a.hex_e7.Thm_GlobalTheory_LineNorm_WedgeMax_exists_comb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_84.hex_33.Thm_GlobalTheory_SecLimit_exists_comb
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_ThetaToObj_exists_comb
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_UU_ExpTotal_exists_comb
import Theorems.hex_19.hex_be.Thm_GlobalTheory_UU_SchurComp_exists_comb
import Theorems.hex_df.hex_e9.Thm_GlobalTheory_ZH_AbPol_exists_comb
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCov GlobalTheory.PairCov.WholeFin
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.BcRead.FinPl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  {t : SAB H X}
namespace GlobalTheory.PairCov.WholeFin
theorem _root_.solution {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] {x : Sp C ⟶ X}
    {Λ : Set (Sp (DualNumber C) ⟶ t.G.left)} {m : ℕ} {f u : Fin m → (Sp (DualNumber C) ⟶ t.G.left)}
    (hf : ∀ k, IsTanAtG t x (f k)) (hi : Indep t x f) {M Q Q' : Matrix (Fin m) (Fin m) C}
    (hM : ∀ b, IsCombAtG t x f (fun k => M k b) (u b)) (hQ : ∀ a b, ‖Q a b‖ ≤ 1) (hQ' : ∀ a b, ‖Q' a b‖ ≤ 1)
    (hQQ : Q * Q' = 1) {i : Fin m} (hN : (M * Q).BlockTriangular (bl i)) (hdet : IsUnit (M * Q).det)
    (hΛ : ∀ cf w, IsCombAtG t x f cf w →
      ((∃ a : Fin m → C, (∀ i, ‖a i‖ ≤ 1) ∧ IsCombAtG t x u a w) ↔ w ∈ Λ)) :
    grNorm t x Λ f i = ‖(M * Q) i i‖⁻¹ := by
  have hu := fun b => comb_tan hf (hM b)
  have h0 := (isUnit_bl hN hdet).ne_zero
  refine IsLeast.csInf_eq ⟨⟨fun k => (M * Q) k i, h0, fun k hk => hN (block_lt_iff.2 (.inr ⟨le_rfl, hk⟩)), ?_, rfl⟩, ?_⟩
  · obtain ⟨w, -, hw⟩ := exists_comb hu fun k => Q k i
    have h1 := tanLinG f hf u M _ w hM hw
    exact ⟨w, (hΛ _ w h1).1 ⟨_, fun k => hQ k i, hw⟩, h1⟩
  · rintro r ⟨cf, h1, h2, ⟨w, hw, hc⟩, rfl⟩
    obtain ⟨a, ha, hc'⟩ := (hΛ cf w hc).2 hw
    have h3 : cf = (M * Q).mulVec (Q'.mulVec a) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQQ, Matrix.mul_one]
      exact hi _ _ _ hc (tanLinG f hf u M _ w hM hc')
    let _ := Matrix.invertibleOfIsUnitDet _ hdet
    have h4 : Q'.mulVec a = (M * Q)⁻¹.mulVec cf := by
      rw [h3, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have h5 := (blockTriangular_mulVec (Matrix.blockTriangular_inv_of_blockTriangular hN) h2).1
    rw [← h4] at h5
    have h6 := (blockTriangular_mulVec hN h5).2
    rw [← h3] at h6
    have h7 : ‖Q'.mulVec a i‖ ≤ 1 := by
      change ‖∑ j, Q' i j * a j‖ ≤ 1
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
      rw [norm_mul]; exact mul_le_one₀ (hQ' _ _) (norm_nonneg _) (ha _)
    refine inv_anti₀ (norm_pos_iff.2 h1) ?_
    rw [h6, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h7
end GlobalTheory.PairCov.WholeFin
