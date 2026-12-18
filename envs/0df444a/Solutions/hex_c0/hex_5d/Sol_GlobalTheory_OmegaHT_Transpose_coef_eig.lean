-- Prove2me | solution 1 for GlobalTheory.OmegaHT.Transpose.coef_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:58:46.939782+00:00
-- url     : https://prove2.me/submissions/c45d133d-7061-4b70-b7a4-cfc5749fcff4

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_OmegaHT_Transpose_comb_unique
import Theorems.hex_f2.hex_94.Thm_GlobalTheory_OmegaHT_Transpose_comb_eig
import Theorems.hex_84.hex_77.Thm_GlobalTheory_OmegaHT_Transpose_valF_eig
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_9c.hex_c9.Thm_GlobalTheory_ChainPts_LatUniq_coef_mul
import Theorems.hex_d0.hex_72.Thm_GlobalTheory_ChainPts_LatUniq_exists_ev
import Theorems.hex_bd.hex_08.Thm_GlobalTheory_ChainPts_LatUniq_exists_ext
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_ChainPts_LatUniq_exists_frames
import Theorems.hex_aa.hex_a1.Thm_GlobalTheory_ChainPts_LatUniq_resM_inj
import Theorems.hex_38.hex_09.Thm_GlobalTheory_ChartFrames_exists_frames
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_exists_ext
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_Ex_UnitVal_exists_ext
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_24.hex_f0.Thm_GlobalTheory_FormPoly_exists_ev
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_aa.hex_48.Thm_GlobalTheory_GeneratorFunctor_Pt_ext_chart
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_4d.hex_21.Thm_GlobalTheory_KS_EndClass_comb_unique
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_67.hex_d1.Thm_GlobalTheory_KS_PtDual_exists_ev
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_MatchCoord_valF_mul
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_1a.hex_8c.Thm_GlobalTheory_Reg_ReframeEx_comb_unique
import Theorems.hex_c8.hex_f3.Thm_GlobalTheory_Reg_VecComb_comb_unique
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_SS_Dil_exists_ext
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SS_PlacesExt_exists_ext
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_ef.hex_52.Thm_GlobalTheory_ShFam_Pad_GenId_ext_chart
import Theorems.hex_52.hex_70.Thm_GlobalTheory_ShFam_Pad_Pull_chart_frame
import Theorems.hex_2b.hex_ac.Thm_GlobalTheory_ShFam_Pad_Pull_exists_fromSpec
import Theorems.hex_ae.hex_74.Thm_GlobalTheory_ShFam_Pad_Pull_valF_mul
import Theorems.hex_15.hex_38.Thm_GlobalTheory_TanBasisLocal_comb_unique
import Theorems.hex_ae.hex_1e.Thm_GlobalTheory_TestPts_ext_chart
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_TorsionZero_exists_ev
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_0d.hex_69.Thm_GlobalTheory_UT_SmallPoint_exists_ev
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_ValuesExist_exists_ext
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_ZH_TorsFrame_valF_mul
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
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.ChainPts.LatUniq (resM_inj coef_mul exists_frames exists_ext exists_ev)
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Transpose
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀} {X : Scheme.{0}} {h : X ⟶ Z.X} {r : ℕ} {x : Fin r → Letter Dw} {b b' : Bool} {F F' : X.Modules}
  {s : ∀ a : Fin Z.m, Fin r → Γ(F, h ⁻¹ᵁ (Z.U a).1)} {s' : ∀ a : Fin Z.m, Fin r → Γ(F', h ⁻¹ᵁ (Z.U a).1)}
namespace GlobalTheory.OmegaHT.Transpose
theorem _root_.solution [IsReduced X] (hopn : ToOpen Z h) (hx : Function.Bijective x) (hF : IsLat Z h x true b F s)
    (hF' : IsLat Z h x true b' F' s') (g : Γ(X, ⊤)) (c : 𝓞 E) (a a' : Fin Z.m) (i j : Fin r) :
    coef true (hF.frame a) (hF.frame a') i j * resG X inf_le_right (eig h g c a' (x j)) =
      resG X inf_le_left (eig h g c a (x i)) * coef true (hF'.frame a) (hF'.frame a') i j := by
  refine GlobalTheory.TestPts.ext_chart h hopn fun k _ w _ _ hw => ?_
  obtain ⟨φ, hφ⟩ := exists_fromSpec (Z.U a).2 (w ≫ h) fun q hq => (hw hq).1
  obtain ⟨φ', hφ'⟩ := exists_fromSpec (Z.U a').2 (w ≫ h) fun q hq => (hw hq).2
  have f := chart_frame Z (a := a) hφ
  have f' := chart_frame Z (a := a') hφ'
  rw [Category.assoc] at f f'
  have k₁ := hF.glue k w a a' φ φ' hφ hφ' j
  have k₂ := congrFun (comb_unique f hx k₁ (hF'.glue k w a a' φ φ' hφ hφ' j)) i
  have k₃ := comb_eig f f' hx k₁ c i
  rw [valF_mul hw, valF_mul hw, valF_eig g c _ hφ _ hw, valF_eig g c _ hφ' _ hw, ← k₂, mul_left_comm, k₃, mul_assoc]
end GlobalTheory.OmegaHT.Transpose
