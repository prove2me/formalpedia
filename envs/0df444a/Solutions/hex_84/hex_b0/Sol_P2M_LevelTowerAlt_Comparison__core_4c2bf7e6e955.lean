-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__core_4c2bf7e6e955
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:16:59.033576+00:00
-- url     : https://prove2.me/submissions/ad03d1a4-f4ae-485e-a563-c9b7fbbe52b4

import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
import Definitions.hex_69.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeFlagTensorStatement
import Definitions.hex_84.hex_75.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RootIdxLast
import Theorems.hex_f2.hex_a2.Thm_P2M_LevelTowerAlt_Comparison__map_comb_d4920de2d2ec
import Theorems.hex_98.hex_81.Thm_P2M_LevelTowerAlt_Comparison__det_pull__377440fe7ba0
import Theorems.hex_25.hex_36.Thm_P2M_LevelTowerAlt_Comparison__deg_pull__1d1a6c87edc6
import Theorems.hex_8f.hex_b5.Thm_P2M_LevelTowerAlt_Comparison__rootIdx_last_0dee308f2dc1
import Theorems.hex_54.hex_07.Thm_P2M_LevelTowerAlt_Comparison__rootSgn_last_a27905ceb458
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_4b.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_secNorm_scale
import Theorems.hex_41.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_pull_isFrameAt
import Theorems.hex_a6.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Flag_tens_gen
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_exists_sub_mem_flagStep
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_HodgePull_secNorm_pull
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_8a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_leadMinor_pos_of_posDef
import Theorems.hex_ad.hex_c9.Thm_GlobalTheory_CompanionTheory_Relay_det_lattice_flag_tensor
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_95.hex_9f.Thm_GlobalTheory_Published_SemiAbelianHomExtension_generic
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_T_degree_lattice_quotient_forms
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_T_det_lattice_flag_tensor
import Theorems.hex_a4.hex_9f.Thm_GlobalTheory_T_section_norm_isomorphic_lines
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_20.hex_91.Thm_LevelTowerAlt_N1_tens_gen
import Theorems.hex_ec.hex_9a.Thm_LevelTowerAlt_chart_ne
import Theorems.hex_04.hex_e1.Thm_LevelTowerAlt_deg_gen
import Theorems.hex_e5.hex_90.Thm_LevelTowerAlt_gen_untens
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_b4.hex_79.Thm_P2M_LevelTowerAlt_Comparison__det_tri_e3814b2837c0
import Theorems.hex_b3.hex_65.Thm_P2M_LevelTowerAlt_Comparison__frame_mat_58b8cb66f65e
import Theorems.hex_41.hex_f5.Thm_P2M_LevelTowerAlt_Comparison__gram_up_fc8b66609c40
import Theorems.hex_0f.hex_ee.Thm_P2M_LevelTowerAlt_Comparison__mono_sum_f6c9b9918028
import Theorems.hex_ad.hex_21.Thm_P2M_LevelTowerAlt_Comparison__prod_sqrt_lead_d00a5b0620dd
import Theorems.hex_3e.hex_b4.Thm_P2M_LevelTowerAlt_Comparison__secNorm_prod_5d75c7d1741f
import Theorems.hex_cb.hex_ab.Thm_P2M_LevelTowerAlt_Comparison__sqrt_det_conj_349812dba027
import Theorems.hex_71.hex_66.Thm_P2M_LevelTowerAlt_Comparison__valAt_prod_f486ef9919ee
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag) (hB : Birational y) {e : CMType H × Fin (D.p + D.q) → Ω}
    (L : CMType H × Fin (D.p + D.q) → HermLine J) (hR : Fl.RootLines (fun r => (L r).a) e)
    (hH : ∀ r, Fl.IsHodgeLine r (e r) (L r))
    {X₂ : Scheme.{0}} (t₂ : SAB H X₂) {Ω₂ : Type} [Field Ω₂] {ξ₂ : Sp Ω₂ ⟶ X₂} (hξ₂ : IsCptGen ξ₂)
    {K₂ : Type} [Fintype K₂] {J₂ : K₂ → Type} [∀ k, Fintype (J₂ k)] {y₂ : (Σ k, J₂ k) → Ω₂}
    (hcov : ∀ p : Cpt ξ₂, ∃ c, InChart ξ₂ (fun c' : (k : K₂) → J₂ k => ∏ k, y₂ ⟨k, c' k⟩) c p)
    {Li₂ : Type} [AddCommGroup Li₂] [Module Ω₂ Li₂] (M₂ : LieModel t₂.G ξ₂ Li₂) (V₂ : CMType H → Lat ξ₂ Li₂)
    {g : 𝔐.X ⟶ X₂} {i : Ω₂ →+* Ω} (hd : GlobalTheory.CompanionTheory.Ar.Dominates 𝔐.ξ ξ₂ g i) (m : SABMap 𝔐.t t₂ g) (j : Li₂ →+ 𝔐.Li)
    (hj : IsExtOver i j)
    (hpt : ∀ a, (𝔐.M.pt (j a)).left ≫ m.φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M₂.pt a).left)
    (hV : ∀ τ, 𝔐.V (.inr τ) = (V₂ τ).pull 𝔐.ξ g j) (U : CMType H → Submodule Ω₂ Li₂) (hvb : ∀ τ, (V₂ τ).IsVB D.q (U τ))
    {n : ℕ} (hn : n = D.q) (s : CMType H → Fin n → Li₂) (hs : ∀ τ, LinearIndependent Ω₂ (s τ)) (hsU : ∀ τ k, s τ k ∈ U τ)
    (A₂ : HermLine J₂) (e₀ : Ω₂)
    (hdeg : (Lat.tens (fun τ => detLat (V₂ τ) (s τ)) fun _ => -1).IsDegOn Set.univ y₂ A₂.a e₀)
    {κ : K₂ → K} {v : (Σ k, J₂ k) → Σ k, J k} (hv : IsBlockMap κ v) (hy : ∀ q, y (v q) = i (y₂ q))
    (hmet : ∀ (z : Sp ℂ ⟶ 𝔐.X) (w : (Σ k, J k) → ℂ), CoordsAt 𝔐.ξ y z w → 𝔐.Interior z →
      ∃ (h : genPt ξ₂ ⤳ centre (z ≫ g)) (b : CMType H → Fin n → Li₂) (T : CMType H → Matrix (Fin n) (Fin n) Ω₂)
        (Γ : CMType H → Matrix (Fin n) (Fin n) ℂ),
        (∀ τ, (V₂ τ).IsFrameAt (b τ) ⟨centre (z ≫ g), h⟩ ∧ (∀ k, b τ k = ∑ k', T τ k' k • s τ k') ∧
          M₂.GramAt t₂.PP.L (z ≫ g) (b τ) (Γ τ) ∧ (Γ τ).PosDef) ∧
        SecNorm ξ₂ y₂ A₂ e₀ (z ≫ g) (fun p => w (v p)) (∏ τ, (T τ).det)⁻¹ (∏ τ, Real.sqrt (Γ τ).det.re)⁻¹)
    (A A' : HermLine J) (ha : A.a = ∑ a, (L (lastRoot D a)).a) (hh : ∀ w, A.h w = ∏ a, (L (lastRoot D a)).h w)
    (hA' : IsPullHerm κ v A₂ A') :
    IsoLineOn (mCoordIdeal y) {w | ∃ z : Sp ℂ ⟶ 𝔐.X, CoordsAt 𝔐.ξ y z w ∧ 𝔐.Interior z} A A' := by
  classical
  subst hn
  have hb₀ : ∀ σ, LinearIndependent Ω (Fl.b σ) := by
    obtain ⟨_, _, -, -, -, h, -⟩ := Fl.generic
    exact h
  choose T₁ hT₁ hu hmain using fun τ => det_pull' (L := V₂ τ) hd hj (hs τ) (hsU τ) (hvb τ) (hb₀ (.inr τ))
    (by rw [← hV]; exact Fl.sub _)
  have D2 := deg_pull' hu hd 𝔐.tie.gen hcov hmain hv hy hdeg
  simp only [← hV] at D2
  rw [← hA'.1] at D2
  have hU : ∏ τ, (T₁ τ).det ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => hu τ
  have he₁ : ∏ a, e (lastRoot D a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => (hR _).1
  have D1 : (Lat.tens (fun τ => detLat (𝔐.V (.inr τ)) (Fl.b (.inr τ))) fun _ => -1).IsDegOn Set.univ y A.a
      (∏ a, e (lastRoot D a)) := by
    refine ⟨he₁, fun q _ ch hch => ?_⟩
    have g1 : ∀ τ k, ((𝔐.V (.inr τ)).gr (Fl.b (.inr τ)) k).IsGenAt q
        (((∏ b, y ⟨b, ch b⟩ ^ (L (lastRoot D (τ, k))).a b) * e (lastRoot D (τ, k))) ^ (-1 : ℤ)) := fun τ k => by
      have h := deg_gen (hR (lastRoot D (τ, k))) hch
      unfold HodgeCpt.Flag.rootLat at h
      rw [rootIdx_last, rootSgn_last] at h
      exact gen_untens (by norm_num) h
    have g2 := Flag.tens_gen (fun τ => detLat (𝔐.V (.inr τ)) (Fl.b (.inr τ))) (fun _ => -1) q _ fun τ => by
      rw [GlobalTheory.T.det_lattice_flag_tensor _ _ _ _ _ _ _ (hb₀ _) (Fl.sub _)]
      exact Flag.tens_gen _ _ q _ (g1 τ)
    rw [g2.2, ha, mono_sum _ (chart_ne hch), smul_eq_mul, ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
    simp only [_root_.zpow_neg_one, zpow_one, Finset.prod_inv_distrib, inv_inv]
    rfl
  set ρ : Ω := (∏ τ, (T₁ τ).det)⁻¹ * i e₀ / ∏ a, e (lastRoot D a) with hρ
  have hρe : ρ * ∏ a, e (lastRoot D a) = (∏ τ, (T₁ τ).det)⁻¹ * i e₀ := div_mul_cancel₀ _ he₁
  have hne : ∀ k, ∃ a, y ⟨k, a⟩ ≠ 0 := by
    obtain ⟨ch, hc⟩ := 𝔐.tie.cover ⟨genPt 𝔐.ξ, specializes_rfl⟩
    exact fun k => ⟨ch k, chart_ne hc k⟩
  obtain ⟨f₁, f₂, hfg, hval⟩ := GlobalTheory.T.degree_lattice_quotient_forms _ Ω 𝔐.ξ K J y Ω _ A.a A'.a _ ρ 𝔐.tie hB hne D1
    (by rw [smul_eq_mul, hρe]; exact D2)
  refine ⟨f₁, f₂, hfg, ?_⟩
  rintro w ⟨z, hzw, hzI⟩ u₁ u₂ huv hu₁
  have hq : genPt 𝔐.ξ ⤳ centre z := 𝔐.all _
  obtain ⟨hp, b, T, Γ, hb, hsec⟩ := hmet z w hzw hzI
  obtain ⟨φ, hφ, hup⟩ := gram_up m hξ₂ 𝔐.tie.gen hd M₂ 𝔐.M j hpt z hq hp
  have hfl : ∀ τ, ∃ cc : Fin D.q → 𝔐.Li, (∀ k, flagStep Ω cc k = flagStep Ω (Fl.b (.inr τ)) k) ∧
      (𝔐.V (.inr τ)).IsFrameAt cc ⟨centre z, hq⟩ := fun τ => by
    obtain ⟨U₁, hU₁, cc, h1, h2⟩ := Fl.sub (.inr τ) ⟨centre z, hq⟩ trivial
    exact ⟨cc, h1, h2 _ trivial hU₁⟩
  choose cc hcf hcv using hfl
  have hjb : ∀ τ, (𝔐.V (.inr τ)).IsFrameAt (fun k => j (b τ k)) ⟨centre z, hq⟩ := fun τ => by
    rw [hV]
    exact FlagPull.pull_isFrameAt hd hj ⟨centre z, hq⟩ hp (hb τ).1
  choose P hP hPu using fun τ => frame_mat (regAt 𝔐.ξ ⟨centre z, hq⟩) (hcv τ).1 ((hjb τ).2.symm.trans (hcv τ).2)
  have hCd : ∀ τ, ((P τ).map φ).det ≠ 0 := fun τ => by
    have := ((hPu τ).map φ).ne_zero
    rwa [RingHom.map_det] at this
  have hpd : ∀ τ, (((P τ).map φ)ᴴ * Γ τ * (P τ).map φ).PosDef := fun τ =>
    (hb τ).2.2.2.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hCd τ))))
  choose tt htt using fun τ (k : Fin D.q) => GrNorm.exists_sub_mem_flagStep (b := Fl.b (.inr τ)) k (x := cc τ k) (by
    rw [← hcf]
    exact Submodule.subset_span ⟨k, Nat.lt_succ_self _, rfl⟩)
  let ν : CMType H × Fin D.q → ℝ := fun a => Real.sqrt (leadMinor (((P a.1).map φ)ᴴ * Γ a.1 * (P a.1).map φ) (a.2 + 1) /
    leadMinor (((P a.1).map φ)ᴴ * Γ a.1 * (P a.1).map φ) a.2)
  have s0 : ∀ a : CMType H × Fin D.q, SecNorm 𝔐.ξ y (L (lastRoot D a)) (e (lastRoot D a)) z w (tt a.1 a.2)⁻¹ (ν a)⁻¹ := by
    intro a
    have h := hH (lastRoot D a) z w hzw hzI (tt a.1 a.2) (ν a)
    rw [rootIdx_last, rootSgn_last, _root_.zpow_neg_one, _root_.zpow_neg_one] at h
    exact h ⟨hq, cc a.1, _, hcf a.1, hcv a.1, htt a.1 a.2, hup _ _ _ _ _ (hb a.1).2.2.1 (hP a.1), hpd a.1, rfl⟩
  have s1 := secNorm_prod hq hzw s0 ha (hh w)
  have hcval : ValAt 𝔐.ξ z (∏ τ, ((P τ).det : Ω)) (∏ τ, ((P τ).map φ).det) := valAt_prod hq _ fun τ => by
    have := hφ (P τ).det
    rwa [RingHom.map_det] at this
  have s2 := RootIso.secNorm_scale (HodgePull.secNorm_pull hd hv hy hA' hq hzw hsec hcval
    (Finset.prod_ne_zero_iff.2 fun τ _ => hCd τ) (-1)) (inv_ne_zero hU)
  have et : ∀ τ, ∏ k, tt τ k = (T₁ τ).det * i (T τ).det * ((P τ).det : Ω) := fun τ => by
    have hm := map_comb hj (hb τ).2.1 (hT₁ τ)
    refine (det_tri (r := D.q) (hb₀ (.inr τ)) (htt τ)
      (T₁ τ * i.mapMatrix (T τ) * (regAt 𝔐.ξ ⟨centre z, hq⟩).subtype.mapMatrix (P τ)) fun k => ?_).symm.trans ?_
    swap
    · rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det]
      rfl
    · rw [hP τ k]
      simp only [hm, Finset.smul_sum, smul_smul, Matrix.mul_apply (N := (regAt 𝔐.ξ ⟨centre z, hq⟩).subtype.mapMatrix (P τ)),
        Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [mul_comm]
      rfl
  have eν : ∀ τ, ∏ k, ν (τ, k) = ‖((P τ).map φ).det‖ * Real.sqrt (Γ τ).det.re := fun τ =>
    (prod_sqrt_lead (hpd τ)).trans (sqrt_det_conj _ _)
  have e1 : ∏ a : CMType H × Fin D.q, (tt a.1 a.2)⁻¹ =
      (∏ τ, (T₁ τ).det)⁻¹ * ((∏ τ, ((P τ).det : Ω)) ^ (-1 : ℤ) * i (∏ τ, (T τ).det)⁻¹) := by
    rw [Finset.prod_inv_distrib, Fintype.prod_prod_type]
    simp only [et, Finset.prod_mul_distrib, map_inv₀, map_prod, _root_.zpow_neg_one, mul_inv]
    ring
  have e2 : ∏ a, (ν a)⁻¹ = ‖∏ τ, ((P τ).map φ).det‖ ^ (-1 : ℤ) * (∏ τ, Real.sqrt (Γ τ).det.re)⁻¹ := by
    rw [Finset.prod_inv_distrib, Fintype.prod_prod_type]
    simp only [eν, Finset.prod_mul_distrib, norm_prod, _root_.zpow_neg_one, mul_inv]
  rw [← e1, ← e2, ← hρe] at s2
  have hνpos : 0 < ∏ a, (ν a)⁻¹ := Finset.prod_pos fun a _ => inv_pos.2 (Real.sqrt_pos.2
    (div_pos (leadMinor_pos_of_posDef (hpd a.1) a.2.2) (leadMinor_pos_of_posDef (hpd a.1) a.2.2.le)))
  have key := GlobalTheory.T.section_norm_isomorphic_lines _ Ω _ K J y A A' _ ρ _ f₁ f₂ u₁ u₂ _ w _ 𝔐.tie.gen hzw he₁ hfg hval s1 s2 hνpos huv hu₁
  have hA := A.pos w fun k => (hzw.1 k).imp fun _ hc => hc.ne_zero
  have hu' : ‖evC w u₁‖ ≠ 0 := norm_ne_zero_iff.2 hu₁
  show (0 : ℝ) = Real.log (‖evC w u₂‖ / ‖evC w u₁‖ * A'.h w / A.h w)
  have : ‖evC w u₂‖ / ‖evC w u₁‖ * A'.h w / A.h w = 1 := by
    rw [div_mul_eq_mul_div, key]
    field_simp
  rw [this, Real.log_one]
end LevelTowerAlt.Comparison₂
