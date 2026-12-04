-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__anCore_45844411c51f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:32:19.362244+00:00
-- url     : https://prove2.me/submissions/7debd274-7448-4416-a4ed-de4839542161

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_c6.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvCEqZeroIffOfSameOrbit
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_6f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsoLineOnEquivalenceStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_99.hex_11.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoEpsT
import Theorems.hex_de.hex_b7.Thm_P2M_LevelTowerAlt_Comparison__psh_mono_db0aa71961a1
import Theorems.hex_b5.hex_d5.Thm_P2M_LevelTowerAlt_Comparison__tendsto_epsT_b404b4d16267
import Theorems.hex_00.hex_9f.Thm_P2M_LevelTowerAlt_Comparison__log_comb_f244ded21510
import Theorems.hex_00.hex_16.Thm_P2M_LevelTowerAlt_Comparison__den_ne_14d354cb1884
import Theorems.hex_7a.hex_28.Thm_P2M_LevelTowerAlt_Comparison__log_defect_f0df7bd9798a
import Theorems.hex_99.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__abs_sum_le_21f458c9a8df
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_72.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_evC_bdry
import Theorems.hex_94.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_evC_mul
import Theorems.hex_5a.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_evC_rename
import Theorems.hex_c0.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_exists_bdry_form
import Theorems.hex_a8.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_isMultiHomog_mul
import Theorems.hex_01.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_isMultiHomog_rename
import Theorems.hex_b0.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_side
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_continuous_of_smooth
import Theorems.hex_44.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_exists_pair_ne
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Dehom_isMultiHomog_mul
import Theorems.hex_e7.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Dict_isMultiHomog_mul
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_4f.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_continuous_of_smooth
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_70.hex_5d.Thm_GlobalTheory_T_block_extension_arith_var
import Theorems.hex_d7.hex_04.Thm_GlobalTheory_T_block_join_inclusions_compat
import Theorems.hex_d9.hex_40.Thm_GlobalTheory_T_block_pullback_herm_line
import Theorems.hex_98.hex_36.Thm_GlobalTheory_T_common_resolution_potential_comparison
import Theorems.hex_91.hex_4e.Thm_GlobalTheory_T_hermitian_combination_smooth_conj
import Theorems.hex_17.hex_1f.Thm_GlobalTheory_T_iso_line_on_equivalence
import Theorems.hex_d3.hex_c8.Thm_GlobalTheory_T_line_isomorphism_defect_function
import Theorems.hex_da.hex_6f.Thm_GlobalTheory_T_line_isomorphism_groupoid_laws
import Theorems.hex_5b.hex_09.Thm_GlobalTheory_T_log_resolution_covers_complex_points
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_b1.hex_92.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRep_a_b735ba1ca580
import Theorems.hex_f7.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__LocRe_congr_292239221ab9
import Theorems.hex_e2.hex_c2.Thm_P2M_LevelTowerAlt_Comparison__log_diff_orbit_81412e7249cc
import Theorems.hex_49.hex_97.Thm_P2M_LevelTowerAlt_Comparison__pot_rsmul_c382fb82da77
import Theorems.hex_c6.hex_b3.Thm_P2M_LevelTowerAlt_Comparison__psh_of_locRe_0e1aa0b16bb4
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
import Theorems.hex_7c.hex_b2.Thm_ReciprocityTheory_AnForm_P_rW_open
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_e6.hex_73.Thm_SheetDecomposition_PF_cst_smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.Build
open MvPolynomial (rename)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (hR : Replace) (hB : BaseSide) (hI : PB.Inputs) (hK : ResK.ResKStatement) {II : IntersectionSystem}
    (hII : IsFullIntersectionSystem II) {K₁ : Type} [Fintype K₁] {J₁ : K₁ → Type} [∀ k, Fintype (J₁ k)] {P₁ : Ideal (MRing J₁)}
    {d : ℕ} {σ : Type} [Fintype σ] [Nonempty σ] {S : PB.AnSys d σ} (Re : PB.Realis S P₁) (alg : AlgOver Re) (m : σ → ℤ)
    (Sg : HermLine J₁) (hSa : Sg.a = (Top.combLine Re.ref m).a)
    (hSh : ∀ x, Re.π x ∉ bdry S.s → Real.log (Sg.h (Re.R.lift x x)) =
      ∑ a, (m a : ℝ) * (Real.log ((Re.ref a).h (Re.R.lift x x)) + S.ph a (Re.π x)))
    {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
    {D : ComponentData II Ψ K J Ω W} (Hd : HodgeData D) {M : XModel D} (Sr : LogLogRegularisationSetting M D.Xo (muLine Hd)) (B : ℕ)
    (hSr : Sr.IsTied) {K₃ : Type} [Fintype K₃] {ρ : K₃ → Type} [∀ k, Fintype (ρ k)] {κ₁ : K₁ → K₃}
    {v₁ : (Σ k, J₁ k) → Σ k, ρ k} {κ₂ : K → K₃} {v₂ : (Σ k, J k) → Σ k, ρ k} {Ω₃ : Type} [Field Ω₃] [CharZero Ω₃]
    {y : (Σ k, ρ k) → Ω₃} {β : MRing ρ} {b : K₃ → ℕ} (hb₁ : IsBlockMap κ₁ v₁) (hb₂ : IsBlockMap κ₂ v₂)
    (he₁ : mCoordIdeal (y ∘ v₁) = P₁) (he₂ : mCoordIdeal (y ∘ v₂) = mCoordIdeal D.y) (har : IsArithVar (mCoordIdeal y) (d + 1))
    (hβ : IsMultiHomog β b) (hβn : β ∉ mCoordIdeal y)
    (hbd₂ : ∀ z ∈ mcPts (mCoordIdeal y), evC z β ≠ 0 → (fun p => z (v₂ p)) ∉ D.Bd)
    (hiso : ∀ L L' : HermLine ρ, IsPullHerm κ₁ v₁ Sg L → IsPullHerm κ₂ v₂ (muVert Hd B) L' →
      IsoLineOn (mCoordIdeal y) {z | z ∈ mcPts (mCoordIdeal y) ∧ evC z β ≠ 0} L L') :
    ∃ (K' : Type) (_ : Fintype K') (ρ' : K' → Type) (_ : ∀ k, Fintype (ρ' k)) (κ : K₃ → K') (v : (Σ k, ρ k) → Σ k, ρ' k)
      (y' : (Σ k, ρ' k) → Ω₃), IsBlockMap κ v ∧ y' ∘ v = y ∧ blockFnField y' = blockFnField y ∧
      IsArithVar (mCoordIdeal y') (d + 1) ∧ ∀ (Mt : ℝ → HermLine ρ') (l : ℝ → σ → HermLine ρ'),
      (∀ t, IsPullHerm (κ ∘ κ₂) (v ∘ v₂) (muReg Hd Sr B t) (Mt t)) →
      (∀ t a, IsPullHerm (κ ∘ κ₁) (v ∘ v₁) (Re.line a t) (l t a)) → ∀ (a b : ℕ) (n : Fin b → Option σ → ℤ), a + b = d + 1 →
      Tendsto (fun t => II K' ρ' (mCoordIdeal y') (a + b) (Fin.append (fun _ : Fin a => Mt t)
          fun j => Top.combLine (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t)) (n j)) -
        II K' ρ' (mCoordIdeal y') (a + b) (Fin.append
          (fun _ : Fin a => Top.combLine (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t)) fun o => o.elim 0 m)
          fun j => Top.combLine (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t)) (n j))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨γ, c, hγ, hγn, hz⟩ := exists_bdry_form Re alg
  have hjb := GlobalTheory.T.block_join_inclusions_compat
  have hn : rename v₁ γ ∉ mCoordIdeal y := fun h => hγn (by
    rw [← he₁, ← hjb.2.1 K₁ J₁ K₃ ρ κ₁ v₁ Ω₃ y hb₁]
    exact h)
  have hBn : β * rename v₁ γ ∉ mCoordIdeal y := fun h => (har.2.1.1.mem_or_mem h).elim hβn hn
  have hBh := Build.isMultiHomog_mul hβ (isMultiHomog_rename hb₁ hγ)
  obtain ⟨K', _, ρ', _, κ, v, y', J', R, Amp, hb, hy, hfield, har', -, -, hpot, hpos, hbad⟩ :=
    GlobalTheory.T.block_extension_arith_var hK K₃ ρ Ω₃ y d _ _ har hBh hBn
  refine ⟨K', inferInstance, ρ', inferInstance, κ, v, y', hb, hy, hfield, har', fun Mt l hMt hl a b n hab => ?_⟩
  have e₀ : imageZ v (mCoordIdeal y') = mCoordIdeal y := by rw [hjb.2.1 K₃ ρ K' ρ' κ v Ω₃ y' hb, hy]
  have hc₁ := hjb.2.2 K₁ J₁ K₃ ρ K' ρ' κ₁ v₁ κ v hb₁ hb
  have hc₂ := hjb.2.2 K J K₃ ρ K' ρ' κ₂ v₂ κ v hb₂ hb
  have e₁ : imageZ (v ∘ v₁) (mCoordIdeal y') = P₁ := by
    rw [hjb.2.1 K₁ J₁ K' ρ' (κ ∘ κ₁) (v ∘ v₁) Ω₃ y' hc₁.1, ← he₁, ← hy]
    rfl
  have e₂ : imageZ (v ∘ v₂) (mCoordIdeal y') = mCoordIdeal D.y := by
    rw [hjb.2.1 K J K' ρ' (κ ∘ κ₂) (v ∘ v₂) Ω₃ y' hc₂.1, ← he₂, ← hy]
    rfl
  obtain ⟨π, hπ, l₁, p₁, q₁⟩ := side hc₁.1 Re e₁ R har' alg
  have hB0 : ∀ z, evC z (rename v (β * rename v₁ γ)) = evC (fun p => z (v p)) β * evC z (rename (v ∘ v₁) γ) := by
    intro z
    rw [evC_rename, evC_mul, evC_rename (v ∘ v₁), evC_rename v₁]
    rfl
  have hbd₁ : ∀ x, π x ∈ bdry S.s → evC (R.lift x x) (rename v (β * rename v₁ γ)) = 0 := fun x hx => by
    rw [hB0, evC_bdry hc₁.1 Re e₁ R l₁ hγ hz x hx, mul_zero]
  obtain ⟨L, s, nb, mb, Wb, C₅, C, t₀, hL, hsec, hsnc, hnorm, hbd, ht₁, -, hm, -⟩ :=
    GlobalTheory.T.common_resolution_potential_comparison hI.pullback K' ρ' _ J' d R Amp (rename v (β * rename v₁ γ)) _ σ S S π π hπ hπ hpot hpos
      (isMultiHomog_rename hb hBh) (fun h => hBn (e₀ ▸ h)) hbad hbd₁ hbd₁
  have ht₀ : 0 < t₀ := (hm (Classical.arbitrary σ)).2.1.1
  have hp₁ := GlobalTheory.T.block_pullback_herm_line K₁ J₁ K' ρ' (κ ∘ κ₁) (v ∘ v₁) hc₁.1
  choose r hr using fun a => (hp₁.1 (Re.ref a)).exists
  have hrs : ∀ a, IsSmoothHerm (r a) := fun a => hp₁.2.1 _ _ (hr a) (Re.ref_smooth a)
  have hla : ∀ t a, (l t a).a = (r a).a := fun t a => by rw [(hl t a).1, (hr a).1, Re.line_deg]
  have hx : ∀ x, R.lift x x ∈ mcPts (mCoordIdeal y') := fun x => R.mem x x (R.mem_U x)
  have hq : ∀ a t, 0 < t → t ≤ t₀ → ∀ x, Real.log ((l t a).h (R.lift x x)) - Real.log ((r a).h (R.lift x x)) =
      S.phT a t (π x) := fun a t h0 h1 x => by
    rw [(hl t a).2, (hr a).2, q₁ a t h0 (h1.trans ht₁) x, add_sub_cancel_left]
  have hlr : ∀ x, 1 ≤ Real.log (rW L s x) := fun x =>
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le (rW_ge L s hnorm x))).2 (rW_ge L s hnorm x)
  have hph : ∀ a, ∀ x ∉ bdry s, |S.ph a (π x)| ≤ |C₅| * Real.log (rW L s x) := fun a x hx => by
    have h1 : _ ≤ S.ph a (π x) ∧ S.ph a (π x) ≤ _ := (hm a).1.2.2.2 x hx
    have := hlr x
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self C₅, abs_nonneg C₅, h1.1, h1.2]
  have hpT : ∀ a t, 0 < t → t ≤ t₀ → ∀ x ∉ bdry s, |S.phT a t (π x)| ≤ (|C| + |C₅|) * Real.log (rW L s x) ∧
      S.phT a t (π x) ≤ |C| := fun a t h0 h1 x hx => by
    obtain ⟨-, h2, h3, -⟩ := (hm a).2.1.2.2 t h0 h1
    have h4 : S.phT a t (π x) ≤ C := h2 x
    have h5 : S.ph a (π x) ≤ S.phT a t (π x) := h3 x hx
    have := hlr x
    have h6 := (abs_le.1 (hph a x hx)).1
    refine ⟨abs_le.2 ⟨?_, ?_⟩, h4.trans (le_abs_self C)⟩ <;> nlinarith [le_abs_self C, abs_nonneg C₅, abs_nonneg C]
  obtain ⟨ref, Cb, hrefs, hev, hun⟩ := hB K J II Ψ Ω W D Hd M Sr B K' ρ' _ J' d R _ _ _ Mt hSr hc₂.1 e₂ hpot hpos hMt
  obtain ⟨L₁, hL₁⟩ := ((GlobalTheory.T.block_pullback_herm_line K₁ J₁ K₃ ρ κ₁ v₁ hb₁).1 Sg).exists
  obtain ⟨L₂, hL₂⟩ := ((GlobalTheory.T.block_pullback_herm_line K J K₃ ρ κ₂ v₂ hb₂).1 (muVert Hd B)).exists
  obtain ⟨f, g, hfg, hdef⟩ := hiso L₁ L₂ hL₁ hL₂
  have hcr := (GlobalTheory.T.iso_line_on_equivalence K' ρ' _ ∅ har'.2.1 (Set.empty_subset _)).2.2.2 K₁ J₁ _ _ σ Re.ref r m hc₁.1 hr
  have hfg' : IsLineIso (mCoordIdeal y') (Top.combLine r m).a ref.a (rename v f) (rename v g) := by
    obtain ⟨t, ht⟩ := hev.exists
    rw [hcr.1, ← hSa, hc₁.2, ← hL₁.1, ← ht.2.1, (hMt t).1, hc₂.2, muReg, smoothRep_a]
    have := (GlobalTheory.T.line_isomorphism_groupoid_laws K₃ ρ _ har.2.1).2.2.2.2 K' ρ' κ v _ hb e₀ _ _ _ _ hfg
    rwa [hL₂.1] at this
  obtain ⟨w, hw, -, hws⟩ := GlobalTheory.T.line_isomorphism_defect_function K' ρ' _ J' d R _ ref _ _ har'.2.1 hfg' ((GlobalTheory.T.hermitian_combination_smooth_conj K' ρ' σ r m).1 hrs) hrefs
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn (OneModel.continuous_of_smooth R.A hws).continuousOn
  have hB₀' : ∀ x, |w (R.lift x x)| ≤ |B₀| := fun x => (hB₀ x trivial).trans (le_abs_self _)
  have hmain : ∀ x ∉ bdry s, (fun p => R.lift x x ((v ∘ v₂) p)) ∉ D.Bd ∧ w (R.lift x x) = ∑ a, (m a : ℝ) * S.ph a (π x) +
      Real.log (ref.h (R.lift x x)) - Real.log ((muVert Hd B).h fun p => R.lift x x ((v ∘ v₂) p)) := by
    intro x hxb
    have hz' : (fun p => R.lift x x (v p)) ∈ mcPts (mCoordIdeal y) := e₀ ▸ (GlobalTheory.T.block_pullback_herm_line K₃ ρ K' ρ' κ v hb).2.2.1 _ _ (hx x)
    have hne : evC (R.lift x x) (rename v (β * rename v₁ γ)) ≠ 0 := fun h => hxb ((hbd x).2 h)
    have hβ' : evC (fun p => R.lift x x (v p)) β ≠ 0 := fun h => hne (by rw [hB0, h, zero_mul])
    refine ⟨hbd₂ _ hz' hβ', ?_⟩
    have hm1 : (fun p => R.lift x x ((v ∘ v₁) p)) ∈ mcPts P₁ := e₁ ▸ hp₁.2.2.1 _ _ (hx x)
    obtain ⟨x₁, hx₁⟩ := GlobalTheory.T.log_resolution_covers_complex_points K₁ J₁ _ _ d Re.R Re.arith _ hm1
    have ε₁ : π x = Re.π x₁ := l₁ x x₁ hx₁
    obtain ⟨u, u', huu, hu, hu'⟩ := OneModel.exists_pair_ne hfg.2 hz'
    have k₁ := hdef _ ⟨hz', hβ'⟩ u u' huu hu
    have k₂ := hw _ (hx x) (rename v u) (rename v u') (by
      have h' : u * f - u' * g ∈ imageZ v (mCoordIdeal y') := e₀ ▸ huu
      have : rename v (u * f - u' * g) ∈ mCoordIdeal y' := h'
      simpa using this) (by rw [evC_rename]; exact hu)
    rw [evC_rename, evC_rename, log_defect hu' hu (ref.pos _ (hx x).1) (HermLine.pos _ _ (hx x).1), hcr.2] at k₂
    rw [log_defect hu' hu (L₂.pos _ hz'.1) (L₁.pos _ hz'.1), hL₁.2, hL₂.2] at k₁
    have k₃ := log_diff_orbit hSa hm1.1 hx₁
    rw [hSh x₁ (fun h => hne (hbd₁ x (ε₁ ▸ h))), log_comb _ _ (Re.R.mem x₁ x₁ (Re.R.mem_U x₁)).1, ← ε₁] at k₃
    simp only [mul_add, Finset.sum_add_distrib, Function.comp_apply] at k₁ k₂ k₃ ⊢
    linarith
  have hcomb : ∀ t, 0 < t → t ≤ t₀ → ∀ x, Real.log ((Top.combLine (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t))
      fun o => o.elim 0 m).h (R.lift x x)) - Real.log ((Top.combLine r m).h (R.lift x x)) =
      ∑ a, (m a : ℝ) * S.phT a t (π x) := fun t h0 h1 x => by
    rw [log_comb _ _ (hx x).1, log_comb _ _ (hx x).1, Fintype.sum_option]
    simp only [Option.elim, Int.cast_zero, zero_mul, zero_add, ← hq _ t h0 h1 x, mul_sub, Finset.sum_sub_distrib]
  have hsm : (0 : ℝ) ≤ ∑ a, |(m a : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∉ bdry s, |Real.log ((Mt t).h (R.lift x x)) - Real.log (ref.h (R.lift x x))| ≤
      (|Cb| + (∑ a, |(m a : ℝ)|) * |C₅| + |B₀|) * Real.log (rW L s x) := by
    filter_upwards [hev] with t ht x hxb
    have h1 := ht.2.2.2.1 x
    have h2 := ht.2.2.2.2 x (hmain x hxb).1
    have h3 := (hmain x hxb).2
    have h4 := abs_le.1 (abs_sum_le m fun a => hph a x hxb)
    have h5 := abs_le.1 (hB₀' x)
    have h6 := hlr x
    have h7 := mul_nonneg hsm (abs_nonneg C₅)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [le_abs_self Cb, abs_nonneg Cb, abs_nonneg B₀]
  refine hR hI II hII K' ρ' _ J' d a b R _ L s nb mb Wb (Option σ) _ Mt _ n (rename v f) (rename v g)
    (fun t z => w z + (Real.log ((Mt t).h z) - Real.log (ref.h z)) - (Real.log ((Top.combLine
      (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t)) fun o => o.elim 0 m).h z) - Real.log ((Top.combLine r m).h z)))
    (|B₀| + (|Cb| + (∑ a, |(m a : ℝ)|) * |C₅| + |B₀|) + (∑ a, |(m a : ℝ)|) * (|C| + |C₅|))
    hab har' hpot hpos hL hsec hsnc hnorm ?_ ?_ ?_ ?_
  · rintro (_ | i)
    · refine ⟨SheetDecomposition.PF.cst ρ', 0, SheetDecomposition.PF.cst_smooth, Eventually.of_forall fun t => ⟨SheetDecomposition.PF.cst_smooth, rfl, ?_, fun x _ => by simp⟩⟩
      intro x j z _ u
      have : (potOf R (SheetDecomposition.PF.cst ρ') + (potOf R Amp).rsmul 0).φ x ∘ (R.A.chart j).symm = fun _ => -1 := by
        funext z
        show Real.log (Real.exp (-1)) + 0 * _ = _
        simp
      exact (this ▸ by simp [ReciprocityTheory.AnForm.levi] :
        0 ≤ ReciprocityTheory.AnForm.levi ((potOf R (SheetDecomposition.PF.cst ρ') + (potOf R Amp).rsmul 0).φ x ∘ (R.A.chart j).symm) z u)
    · refine ⟨r i, 1 + (|C| + |C₅|), hrs i, ?_⟩
      filter_upwards [Ioc_mem_nhdsGT ht₀, (tendsto_epsT C).eventually_le_const one_pos] with t ht hε
      have hs : IsSmoothHerm (l t i) := hp₁.2.1 _ _ (hl t i) (Re.line_smooth i t ht.1 (ht.2.trans ht₁))
      obtain ⟨a1, -, -, -, a2, -⟩ := (hm i).2.1.2.2 t ht.1 ht.2
      refine ⟨hs, hla t i, ?_, fun x hxb => ?_⟩
      · have hP := isPotentialAdd R.A _ _ (hm i).1.1 (isPotential_ofFun _ _ a1)
        refine psh_mono (isPotential_potOf R hs) hpot hpos (hε.trans (le_add_of_nonneg_right (by positivity))) ?_
        refine psh_of_locRe (isPotentialAdd _ _ _ (isPotential_potOf R hs) (pot_rsmul hpot _))
          (isPotentialAdd _ _ _ hP (pot_rsmul hpot _)) (fun x => LocRe.congr (p₁ i _ (hr i) x trivial) ?_) a2
        filter_upwards [(R.isOpen_U x).mem_nhds (R.mem_U x)] with z hz
        have h1 := log_diff_orbit (hla t i) (hx z).1 (R.compat x z z ⟨hz, R.mem_U z⟩)
        rw [hq i t ht.1 ht.2] at h1
        show Real.log ((l t i).h (R.lift x z)) + _ - ((S.th i).φ (π x) (π z) + S.phT i t (π z) + _) =
          Real.log ((r i).h (R.lift x z)) - (S.th i).φ (π x) (π z)
        linarith
      · have h1 := hpT i t ht.1 ht.2 x hxb
        have h2 := hlr x
        show _ ≤ Real.log ((l t i).h _) - _ ∧ Real.log ((l t i).h _) - _ ≤ _
        rw [hq i t ht.1 ht.2]
        exact ⟨by nlinarith [(abs_le.1 h1.1).1], by linarith [h1.2, abs_nonneg C₅]⟩
  · refine ⟨ref, |Cb| + (∑ a, |(m a : ℝ)|) * |C₅| + |B₀|, hrefs, ?_⟩
    have hle : Cb ≤ |Cb| + (∑ a, |(m a : ℝ)|) * |C₅| + |B₀| := by
      linarith [le_abs_self Cb, abs_nonneg B₀, mul_nonneg hsm (abs_nonneg C₅)]
    filter_upwards [hev, hlow] with t ht h1
    exact ⟨ht.1, ht.2.1, psh_mono (isPotential_potOf R ht.1) hpot hpos hle ht.2.2.1,
      fun x hxb => ⟨by linarith [(abs_le.1 (h1 x hxb)).1], (ht.2.2.2.1 x).trans hle⟩⟩
  · filter_upwards [hev, hlow, Ioc_mem_nhdsGT ht₀] with t ht h1 h2
    refine ⟨?_, fun z hz u u' huu hu => ?_, fun x hxb => ?_⟩
    · convert hfg' using 1
      · simp only [Top.combLine, Fintype.sum_option, Option.elim, zero_smul, zero_add, hla]
      · exact ht.2.1
    · have hu' := den_ne har'.2.1.1 hfg'.2 hz huu hu
      beta_reduce
      rw [hw z hz u u' huu hu, log_defect hu' hu (ref.pos _ hz.1) (HermLine.pos _ _ hz.1),
        log_defect hu' hu ((Mt t).pos _ hz.1) (HermLine.pos _ _ hz.1)]
      ring
    · rw [hcomb t h2.1 h2.2]
      have h3 := abs_le.1 (abs_sum_le m fun a => (hpT a t h2.1 h2.2 x hxb).1)
      have h4 := abs_le.1 (h1 x hxb)
      have h5 := abs_le.1 (hB₀' x)
      have h6 := mul_le_mul_of_nonneg_left (hlr x) (abs_nonneg B₀)
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  · intro K₀ hK₀ hKc
    obtain ⟨Rm, hRm⟩ := hKc.exists_bound_of_continuousOn ((rW_open R.A L s hL hsec).1.mono hK₀)
    have h1 := Metric.tendstoUniformlyOn_iff.1 (hun K₀ (fun x hx => (hmain x (hK₀ hx)).1) hKc)
    have h2 : Tendsto (fun t : ℝ => (∑ a, |(m a : ℝ)|) * (t ^ ((1 : ℝ) / 3) + |epsT C t| * Rm)) (𝓝[>] 0) (𝓝 0) := by
      have a1 : Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [Real.zero_rpow (by norm_num)] at this
      simpa using (a1.add ((tendsto_epsT C).abs.mul_const Rm)).const_mul (∑ a, |(m a : ℝ)|)
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [h1 _ (half_pos hε), h2.eventually_lt_const (half_pos hε), Ioc_mem_nhdsGT ht₀] with t a1 a2 a3 x hxK
    have b1 := a1 x hxK
    have b2 : ∀ i, |S.phT i t (π x) - S.ph i (π x)| ≤ t ^ ((1 : ℝ) / 3) + |epsT C t| * Rm := fun i => by
      obtain ⟨-, -, c1, -, -, -, c2, -⟩ := (hm i).2.1.2.2 t a3.1 a3.2
      have c3 : S.ph i (π x) ≤ S.phT i t (π x) := c1 x (hK₀ hxK)
      have c4 : S.phT i t (π x) ≤ S.ph i (π x) + _ + _ := c2 x (hK₀ hxK)
      have c5 : epsT C t * rW L s x ≤ |epsT C t| * Rm := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hRm x hxK) (abs_nonneg _))
      rw [abs_of_nonneg (sub_nonneg.2 c3)]
      linarith
    have b3 := abs_le.1 (abs_sum_le m b2)
    rw [Real.dist_eq, abs_lt] at b1 ⊢
    rw [hcomb t a3.1 a3.2, (hmain x (hK₀ hxK)).2]
    simp only [mul_sub, Finset.sum_sub_distrib] at b3
    constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]
end LevelTowerAlt.Comparison₂
