-- Prove2me | solution 1 for GlobalTheory.ZH.GoodOut.nonempty_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:40:25.844402+00:00
-- url     : https://prove2.me/submissions/e38e2d43-7634-4748-a9b6-2d1b932864cf

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjSpaceMapOfLocalSectionsNoCommonZero
import Definitions.hex_33.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionProjSpaceOfSections
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_a1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureZmodPowEqTopOfMeetsTorsionCosets
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSection
import Definitions.hex_f0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasis
import Definitions.hex_db.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSection
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalThetaSectionFibreNonzero
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_0b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedOverring
import Theorems.hex_3a.hex_f4.Thm_GlobalTheory_ZH_GoodOut_exists_unif
import Theorems.hex_fc.hex_5c.Thm_GlobalTheory_ZH_GoodOut_endo_and_isoExt
import Theorems.hex_ef.hex_61.Thm_GlobalTheory_ZH_GoodOut_comb_mem
import Theorems.hex_f6.hex_c5.Thm_GlobalTheory_ZH_GoodOut_valR_comb
import Theorems.hex_ea.hex_63.Thm_GlobalTheory_ZH_GoodOut_exists_comb_ne_zero
import Theorems.hex_0f.hex_4d.Thm_GlobalTheory_ZH_GoodOut_comb_indep
import Theorems.hex_49.hex_90.Thm_GlobalTheory_ZH_GoodOut_immersedBy_comb
import Theorems.hex_33.hex_02.Thm_GlobalTheory_ZH_GoodOut_sect_hom
import Theorems.hex_33.hex_ad.Thm_GlobalTheory_ZH_GoodOut_sect_fst
import Theorems.hex_6e.hex_80.Thm_GlobalTheory_ZH_GoodOut_snd_sect
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_ZH_GoodOut_valR_tr
import Theorems.hex_de.hex_9f.Thm_GlobalTheory_ZH_GoodOut_nonzeroLocus_tr
import Theorems.hex_87.hex_ec.Thm_GlobalTheory_ZH_GoodOut_le_chart_iff
import Theorems.hex_dc.hex_3c.Thm_GlobalTheory_ZH_GoodOut_genVal_comb
import Theorems.hex_05.hex_76.Thm_GlobalTheory_ZH_GoodOut_TT_eq_bot
import Theorems.hex_ba.hex_2f.Thm_GlobalTheory_ZH_GoodOut_th_mem_and_inv_mem
import Theorems.hex_9b.hex_b5.Thm_GlobalTheory_ZH_GoodOut_span_div
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_OpenSubgroupScheme_exists_point
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_a5.hex_33.Thm_GlobalTheory_ThetaFibre_exists_mem_nonzeroLocus_fibre
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_ZH_ImmProj_exists_closedImmersion_of_immBy
import Theorems.hex_83.hex_0c.Thm_GlobalTheory_ZH_LocThetaConv_exists_point
import Theorems.hex_82.hex_7b.Thm_GlobalTheory_ZH_PreModel_pre_sec
import Theorems.hex_97.hex_0f.Thm_GlobalTheory_ZH_PreSec_exists_matrix
import Theorems.hex_2c.hex_22.Thm_GlobalTheory_ZH_PreSec_indep_fibre
import Theorems.hex_31.hex_42.Thm_GlobalTheory_ZH_ZHPre_eq_of_genVal
import Theorems.hex_3b.hex_9b.Thm_GlobalTheory_ZH_exists_secOn_genVal_of_bases
import Theorems.hex_68.hex_85.Thm_GlobalTheory_ZH_immBy_of_spans
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GoodOut
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable (ρ : S.Real) (c : CubicalStr ρ.P.A ⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩)
open PreModel
namespace GlobalTheory.ZH.GoodOut
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) [hA : ArithBase o Ω] [IsIntegrallyClosed S.R] :
    Nonempty (ZHOut ρ (affModel S) ⊤ (RatModel.Lat.const (affModel S) S.J)) := by
  have := hA.ded
  have : IsNoetherianRing S.R := isNoetherianRing_of_fg S.fg
  obtain ⟨c⟩ := (hL.cube (Sp S.R) ρ.P ⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩ rfl).1
  let Q := pre ρ c
  have hne : ((⊤ : (affModel S).Z.Opens) : Set (affModel S).Z).Nonempty := ⟨genericPoint _, trivial⟩
  obtain ⟨hSec, hAb, -⟩ := pre_sec ρ c
  obtain ⟨hEndo, hIso⟩ := endo_and_isoExt Q (ZJ.isNormalScheme_sp S.R)
  have hN : 4 ≤ S.N := by
    have h : 2 ≤ ρ.n ^ ρ.k := ρ.n_prime.two_le.trans (Nat.le_self_pow (by have := ρ.two_le; omega) _)
    rw [ρ.N_eq]
    exact Nat.pow_le_pow_left h 2
  have himm := immBy_of_spans hL.ample ρ.P hN ρ.s fun σ => (ρ.s_basis σ).exists
  have hcov : ⨆ i, nonzeroLocus (tr ρ.P (ρ.s i)) = ⊤ := by
    have h := himm.1
    simp only [Set.mem_univ, iSup_pos] at h
    simp only [nonzeroLocus_tr]
    rw [← Scheme.Hom.preimage_iSup, h]
    rfl
  have hmat : ∀ (W : (affModel S).Z.Opens) (x₀ : S.Gam) (b : Matrix S.J S.J Ω), (∀ z ∈ W, x₀ ∈ S.supI (affModel S) z ∧
      (RatModel.Lat.const (affModel S) S.J).E z = Submodule.span ((affModel S).O z) (Set.range b)) →
      ∃ B C : Matrix S.J S.J Γ((affModel S).Z, W), C * B = 1 ∧ ∀ i, GenVal ρ (affModel S) ⊤ Q.u₀ Q.G Q.φ Q.L.L Q.w S.N
        ρ.s (fun l => b i l / S.th x₀) _ (comb (Z := Sp S.R) ρ.P.A.hom (fun i => tr ρ.P (ρ.s i)) W (B i)) := by
    intro W x₀ b hb
    obtain ⟨B, C, h₁, h₂⟩ := PreSec.exists_matrix (affModel S) W (Matrix.of fun i l => b i l / S.th x₀) fun z hz =>
      (hb z hz).2.trans (span_div _ b (hb z hz).1.1 (th_mem_and_inv_mem ρ hL hL₂ (hb z hz).1).1
        (th_mem_and_inv_mem ρ hL hL₂ (hb z hz).1).2)
    exact ⟨B, C, h₁, fun i => genVal_comb ρ c _ _ W _ _ fun h => h₂ h i⟩
  exact ⟨{
    u₀ := Q.u₀
    u₀_gen := Q.u₀_gen
    G := Q.G
    grp := Q.grp
    comm := Q.comm
    semi := Q.semi
    dim := Q.dim
    qproj := Q.qproj
    φ := Q.φ
    cart := Q.cart
    L := Q.L
    cub := Q.cub
    sym := Q.sym
    w := Q.w
    w_gen := Q.w_gen
    w_rig := Q.w_rig
    hypS := ρ.hypS
    endo := hEndo
    isoExt := fun n x x' hx ε ε' _ _ => hIso n x x' hx ε ε'
    split := Q.split
    ab := hAb.trans (Set.eq_univ_of_forall fun z => TT_eq_bot ρ hL hL₂ z).symm
    pol := fun W _ => ⟨(StrictPull.polPull ρ.P W.ι).ample, (StrictPull.polPull ρ.P W.ι).ktriv⟩
    sec := hSec
    unif := fun R _ _ _ _ _ _ _ ξ _ h => @exists_unif hL _ ρ.P R _ _ _ _ _ ξ _ h
    theta := fun W x₀ hx => by
      obtain ⟨u, hu, h⟩ : ∃ u : Γ((affModel S).Z, W), IsUnit u ∧
          ((W : Set (affModel S).Z).Nonempty → valF (affModel S).pt W u = (S.th x₀)⁻¹) := by
        by_cases hW : (W : Set (affModel S).Z).Nonempty
        · obtain ⟨u, hu⟩ := (RatModel.mem_ringOn_iff_exists hW).1
            (RatModel.mem_ringOn.2 fun z hz => (th_mem_and_inv_mem ρ hL hL₂ (hx z hz)).2)
          obtain ⟨v, hv⟩ := (RatModel.mem_ringOn_iff_exists hW).1
            (RatModel.mem_ringOn.2 fun z hz => (th_mem_and_inv_mem ρ hL hL₂ (hx z hz)).1)
          refine ⟨u, IsUnit.of_mul_eq_one v ((affModel S).res_injective W hW ?_), fun _ => hu⟩
          rw [map_mul, map_one, RatModel.res_apply, RatModel.res_apply, hu, hv,
            inv_mul_cancel₀ (hx _ hW.some_mem).1]
        · exact ⟨1, isUnit_one, fun h => absurd h hW⟩
      refine ⟨comb (Z := Sp S.R) ρ.P.A.hom (fun _ : Unit => tr ρ.P ρ.th₁) W (fun _ => u), comb_mem _ _ _ _,
        genVal_comb ρ c 1 (fun _ : Unit => ρ.th₁) W _ _ fun hW _ => h hW, fun K _ _ x hxW => ?_⟩
      obtain ⟨y, hy, e⟩ := ThetaFibre.exists_mem_nonzeroLocus_fibre hL₂.secBaseChangeAny S.R ρ.P ρ.th₁ ρ.th₁_basis
        (x (IsLocalRing.closedPoint K))
      have hy' : (snd (baseOver (Sp S.R)) ρ.P.A).left y ∈ nonzeroLocus (tr ρ.P ρ.th₁) := by
        rw [nonzeroLocus_tr]
        exact (congrArg (fun q => q y ∈ nonzeroLocus ρ.th₁) (snd_sect ρ.P)).mpr hy
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy'
      have := ρ.P.isAb.smooth
      obtain ⟨g, hg, hO⟩ := LocThetaConv.exists_point (Y := Sp S.R) ρ.P.A.hom x _ _ hj e
      have hU := le_preimage_mono _ (Scheme.basicOpen_le _ _) hO
      have hW : ⊤ ≤ (g ≫ ρ.P.A.hom) ⁻¹ᵁ W := hg ▸ (top_le_preimage_iff _ _).2 hxW
      refine ⟨g, j, hg, fun h0 => ?_⟩
      have h1 := (valR_comb (Z := Sp S.R) ρ.P.A.hom (fun _ : Unit => tr ρ.P ρ.th₁) W (fun _ => u) g j hW
        hU).symm.trans h0
      rw [Fintype.sum_unique] at h1
      exact mul_ne_zero ((valR_eq _ W hW u).trans_ne (hu.map _).ne_zero)
        ((le_preimage_basicOpen_iff _ hU _).1 hO).ne_zero h1
    secOf := exists_secOn_genVal_of_bases o Ω S ρ _ _ _ Q hne fun W x₀ b hb => by
      obtain ⟨B, C, -, h⟩ := hmat W x₀ b hb
      exact ⟨_, fun i => ⟨comb_mem _ _ _ _, h i⟩⟩
    sections := fun W x₀ b hb => by
      obtain ⟨B, C, hC, h⟩ := hmat W x₀ b hb
      refine ⟨_, fun i => ⟨comb_mem _ _ _ _, h i⟩, fun K _ _ x hx => ?_⟩
      have hW := (top_le_preimage_iff _ _).2 hx
      refine ⟨fun g hg => exists_comb_ne_zero (Z := Sp S.R) ρ.P.A.hom _ W B C hC hcov g
        ((congrArg (⊤ ≤ · ⁻¹ᵁ W) hg).mpr hW), comb_indep (Z := Sp S.R) ρ.P.A.hom _ W B C hC x hW fun a ha => ?_⟩
      refine PreSec.indep_fibre hL.secBaseChange ρ.P (by omega) (by rw [ρ.card, ρ.g_eq]) ρ.s
        (fun σ => (ρ.s_basis σ).exists) x a fun r j hr hj => ?_
      have e : (r ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left) ≫ sect ρ.P = r := by
        rw [Category.assoc, snd_sect, Category.comp_id]
      have hj' := (le_chart_iff ρ.P S.N (r ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left) j).2 (e.symm ▸ hj)
      refine Eq.trans ?_ (ha _ j (by rw [← sect_fst, ← Category.assoc, e, hr]) hj')
      exact Finset.sum_congr rfl fun l _ => congrArg (a l * ·)
        ((valR_tr ρ.P (ρ.s l) _ _ hj').trans (by rw [e])).symm
    imm := fun W x₀ b hb σ hσ => by
      obtain ⟨B, C, hC, h⟩ := hmat W x₀ b hb
      obtain rfl : σ = _ := funext fun i => Q.eq_of_genVal hne _ _ _ _ _ _ (hσ i).2 (h i)
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card S.J = m + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
      let e : Fin (m + 1) ≃ S.J := (Fintype.equivFinOfCardEq hm).symm
      obtain ⟨ψ, h₁, h₂, h₃⟩ := ImmProj.exists_closedImmersion_of_immBy _ _ _ _ _ ρ.s m e himm
      have : IsIntegral ρ.P.A.left := Q.isIntegral
      refine immersedBy_comb (Z := Sp S.R) ρ.P.A.hom _ W B C hC (LB.isLB_linComb ρ.P.isLB _ _) (affModel S).s (𝟙 _)
        hcov e (sect ρ.P ≫ ψ) (by rw [Category.assoc, h₂, sect_hom, Category.comp_id]) ?_
      rintro K _ x v ⟨j, u, hj, hv⟩
      rw [← Category.assoc]
      exact h₃ K _ v ⟨j, u, (le_chart_iff ρ.P _ x j).1 hj, fun l =>
        (hv l).trans (congrArg (_ * ·) (valR_tr ρ.P (ρ.s l) x j hj))⟩ }⟩
end GlobalTheory.ZH.GoodOut
