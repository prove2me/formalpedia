-- Prove2me | solution 1 for GlobalTheory.AntiIsom.not_antiIsometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:06:11.625042+00:00
-- url     : https://prove2.me/submissions/0c8e4942-cb7b-4d4d-8296-95e091b84347

import Mathlib
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Definitions.hex_b1.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicIndexSums
import Definitions.hex_bd.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegralBasisReduction
import Definitions.hex_5f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotAntiIsometryOfTriangularRelatedPeriods
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_de.hex_cb.Thm_GlobalTheory_LevelCusp_hermC_of_herm
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ad.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hC_add_right
import Theorems.hex_02.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hC_sum_right
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ea.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralBasisReduction_hermC_normal
import Theorems.hex_7e.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicIndexSums_hC_sum_right
import Theorems.hex_06.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalComplementLines_emb_smul
import Theorems.hex_68.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_FD_hC_add_right
import Theorems.hex_86.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_FD_hC_smul_right
import Theorems.hex_75.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_FD_hC_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero


section
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
open scoped ComplexConjugate
noncomputable section
namespace GlobalTheory.AntiIsom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open NumberField AlgebraicGeometry CategoryTheory in
open scoped Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} in
private theorem exists_emb_not_mem_conjEmb_mem_Ψ (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) :
    ∃ σ τ : E →+* ℂ, σ ∉ X.Ψ ∧ τ ∈ X.Ψ ∧ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.conjEmb σ = τ := by
  have hconj : ∀ σ : E →+* ℂ, _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.conjEmb σ = ComplexEmbedding.conjugate σ := fun σ => by
    ext t; simp [_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.conjEmb, ComplexEmbedding.conjugate_coe_eq]
  obtain ⟨ρ⟩ : Nonempty (E →+* ℂ) := inferInstance
  by_cases hρ : ρ ∈ X.Ψ
  · refine ⟨ComplexEmbedding.conjugate ρ, ρ, (X.cmType ρ).1 hρ, hρ, ?_⟩
    ext t
    simp [_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.conjEmb, ComplexEmbedding.conjugate_coe_eq]
  · refine ⟨ρ, _, hρ, ?_, rfl⟩
    rw [hconj]
    by_contra h
    exact hρ ((X.cmType ρ).2 h)
open NumberField AlgebraicGeometry CategoryTheory in
open scoped Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} in
private theorem hermC_self_re_eq_neg_sum_normSq_of_p0_eq_zero (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (h0 : X.p0 = 0) (τ : X.Ψ) :
    ∃ P : Matrix (Fin r) (Fin r) ℂ, P.det ≠ 0 ∧ ∀ p : Fin r → ℂ,
      (_root_.ReciprocityTheory.ChartRestriction.G.FD.hermC (↑τ) X.Gm p p).re = -∑ a, Complex.normSq ((P⁻¹ *ᵥ p) a) := by
  obtain ⟨P, hP, hG⟩ := X.signature τ
  refine ⟨P, hP, fun p => ?_⟩
  rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.IntegralBasisReduction.hermC_normal X hP _ hG p p]
  simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.sgn, h0, mul_assoc, Complex.mul_conj, Complex.re_sum]
open NumberField AlgebraicGeometry CategoryTheory in
open scoped Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} in
private theorem hermC_col_emb_eq_of_not_mem_Ψ (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r) (v : Fin r → E)
    {σ τ : E →+* ℂ} (hσ : σ ∉ X.Ψ) (hτ : τ ∈ X.Ψ) (hστ : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.conjEmb σ = τ) (i : ℕ)
    (hi : X.p0 - 1 - i < r) :
    _root_.Formalism.L2.PjFree.perFr X x v σ i =
      _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨X.p0 - 1 - i, hi⟩) (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v) := by
  subst hστ
  unfold _root_.Formalism.L2.PjFree.perFr
  rw [dif_neg hσ, dif_pos hτ, dif_pos hi]
open NumberField AlgebraicGeometry CategoryTheory in
open scoped Matrix in
open scoped ComplexConjugate in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} in
private theorem hermC_first_col_self_re_pos (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) {x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hx : x ∈ X.dom)
    (τ : X.Ψ) (hp : 0 < X.p0) (hr : 0 < r) :
    0 < (_root_.ReciprocityTheory.ChartRestriction.G.FD.hermC (↑τ) X.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ) ⟨0, hr⟩)
      (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x τ) ⟨0, hr⟩)).re := by
  have hx' : x ∈ _root_.ReciprocityTheory.ChartRestriction.G.FD.GG X.Ψ X.Gm X.p0 := hx
  have h := (hx' τ).2 ⟨1, by omega⟩
  have h1 : _root_.ReciprocityTheory.ChartRestriction.G.FD.psgn X.p0 1 = 1 := by simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.psgn, _root_.ReciprocityTheory.ChartRestriction.G.FD.sgn, hp]
  simp only [h1, one_mul] at h
  simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.dmin, _root_.ReciprocityTheory.ChartRestriction.G.FD.lminor, _root_.ReciprocityTheory.ChartRestriction.G.FD.gram, Matrix.det_fin_one] at h
  exact h
end GlobalTheory.AntiIsom
end
end

set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.AntiIsom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open NumberField AlgebraicGeometry CategoryTheory
open scoped Matrix
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.AntiIsom
namespace _root_.GlobalTheory.AntiIsom
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X X' : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r), X.Ψ = X'.Ψ → X.p0 = X'.p0 → 1 ≤ r → ∀ (a : GL (Fin r) E), (∀ u v, _root_.ReciprocityTheory.ChartRestriction.G.FD.herm X'.Gm ((a : Matrix (Fin r) (Fin r) E) *ᵥ u) ((a : Matrix (Fin r) (Fin r) E) *ᵥ v) = -1 * _root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm u v) → ∀ (m : (E →+* ℂ) → ℕ), (∀ τ ∈ X.Ψ, m τ = r - X.p0) → (∀ τ ∉ X.Ψ, m τ = X.p0) → ∀ x ∈ X.dom, ∀ x' ∈ X'.dom, ∀ (A : (E →+* ℂ) → ℕ → ℕ → ℂ), (∀ τ i j, j < i → A τ i j = 0) → (∀ τ, ∀ i < m τ, ∀ v ∈ X.Λ, _root_.Formalism.L2.PjFree.perFr X' x' ((a : Matrix (Fin r) (Fin r) E) *ᵥ v) τ i = ∑ j ∈ Finset.range (m τ), A τ i j * _root_.Formalism.L2.PjFree.perFr X x v τ j) → False := by
  intro E _ _ _ r X X' hΨ hp r1 a ha m _ hmout x hx x' hx' A hA hrel
  have hr : 0 < r := r1
  have hiso : ∀ (τ : E →+* ℂ) (u v : Fin r → ℂ),
      _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X'.Gm (((a : Matrix (Fin r) (Fin r) E).map τ) *ᵥ u)
        (((a : Matrix (Fin r) (Fin r) E).map τ) *ᵥ v) = -_root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X.Gm u v := by
    intro τ u v
    have h := _root_.GlobalTheory.LevelCusp.hermC_of_herm (ε := -1) ha τ u v
    simpa using h
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := exists_emb_not_mem_conjEmb_mem_Ψ X
  have hτ' : τ ∈ X'.Ψ := hΨ ▸ hτ
  have hσ' : σ ∉ X'.Ψ := hΨ ▸ hσ
  rcases Nat.eq_zero_or_pos X.p0 with h0 | hp0
  · obtain ⟨P, hP, hPf⟩ := hermC_self_re_eq_neg_sum_normSq_of_p0_eq_zero X h0 ⟨τ, hτ⟩
    obtain ⟨P', _, hPf'⟩ := hermC_self_re_eq_neg_sum_normSq_of_p0_eq_zero X' (hp ▸ h0) ⟨τ, hτ'⟩
    let p : Fin r → ℂ := Pi.single ⟨0, hr⟩ 1
    have e1 := hPf p
    have e2 := hPf' ((a : Matrix (Fin r) (Fin r) E).map τ *ᵥ p)
    simp only at e1 e2
    rw [hiso, Complex.neg_re, e1] at e2
    have s1 : 0 ≤ ∑ i, Complex.normSq ((P⁻¹ *ᵥ p) i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have s2 : 0 ≤ ∑ i, Complex.normSq ((P'⁻¹ *ᵥ ((a : Matrix (Fin r) (Fin r) E).map τ *ᵥ p)) i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hzero : ∑ i, Complex.normSq ((P⁻¹ *ᵥ p) i) = 0 := by linarith
    have hw : P⁻¹ *ᵥ p = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).1
        hzero i (Finset.mem_univ _)
      simpa using h
    have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
    have hp0 : p = 0 := by
      calc p = (P * P⁻¹) *ᵥ p := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    have h := congrFun hp0 ⟨0, hr⟩
    simp [p] at h
  · have hi : X.p0 - 1 - (X.p0 - 1) < r := by omega
    have hi' : X'.p0 - 1 - (X.p0 - 1) < r := by omega
    have hlat : ∀ v ∈ X.Λ,
        _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X'.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x' ⟨τ, hτ'⟩) ⟨0, hr⟩)
          ((a : Matrix (Fin r) (Fin r) E).map τ *ᵥ _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v) =
        A σ (X.p0 - 1) (X.p0 - 1) *
          _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩) (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v) := by
      intro v hv
      have h := hrel σ (X.p0 - 1) (by rw [hmout σ hσ]; omega) v hv
      rw [hmout σ hσ, Finset.sum_eq_single (X.p0 - 1)] at h
      · rw [hermC_col_emb_eq_of_not_mem_Ψ X' x' _ hσ' hτ' hστ _ hi', hermC_col_emb_eq_of_not_mem_Ψ X x v hσ hτ hστ _ hi] at h
        have e1 : (⟨X.p0 - 1 - (X.p0 - 1), hi⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext (by simp)
        have e2 : (⟨X'.p0 - 1 - (X.p0 - 1), hi'⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext (by simp; omega)
        have emb_mul : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ ((a : Matrix (Fin r) (Fin r) E) *ᵥ v) =
            (a : Matrix (Fin r) (Fin r) E).map τ *ᵥ _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v := by
          funext k
          exact RingHom.map_mulVec τ (a : Matrix (Fin r) (Fin r) E) v k
        rw [e1, e2, emb_mul] at h
        exact h
      · intro j hj hne
        rw [hA σ _ _ (by simp at hj; omega), zero_mul]
      · intro h
        simp at h
        omega
    have emb_add : ∀ v w : Fin r → E,
        _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ (v + w) = _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v + _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ w := by
      intro v w; funext k; simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb]
    have emb_smul : ∀ (e : E) (v : Fin r → E),
        _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ (e • v) = τ e • _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v := by
      intro e v; funext k; simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb]
    have hE : ∀ v : Fin r → E,
        _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X'.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x' ⟨τ, hτ'⟩) ⟨0, hr⟩)
          ((a : Matrix (Fin r) (Fin r) E).map τ *ᵥ _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v) =
        A σ (X.p0 - 1) (X.p0 - 1) *
          _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩) (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ v) := by
      intro v
      have hv : v ∈ Submodule.span E (X.Λ : Set (Fin r → E)) := by
        rw [X.Λ_span]; trivial
      induction hv using Submodule.span_induction with
      | mem v hv => exact hlat v hv
      | zero =>
        have h0 : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ (0 : Fin r → E) = (0 : ℂ) • _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ 0 := by
          funext k; simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb]
        rw [h0, Matrix.mulVec_smul, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_smul_right, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_smul_right]
        simp
      | add v w _ _ h1 h2 =>
        rw [emb_add, Matrix.mulVec_add, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_add_right, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_add_right, h1, h2, mul_add]
      | smul e v _ h =>
        rw [emb_smul, Matrix.mulVec_smul, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_smul_right, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_smul_right, h]
        ring
    have hC : ∀ z : Fin r → ℂ,
        _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X'.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x' ⟨τ, hτ'⟩) ⟨0, hr⟩)
          ((a : Matrix (Fin r) (Fin r) E).map τ *ᵥ z) =
        A σ (X.p0 - 1) (X.p0 - 1) *
          _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩) z := by
      intro z
      rw [pi_eq_sum_univ z, Matrix.mulVec_sum, _root_.ReciprocityTheory.ChartRestriction.G.FD.IsotropicIndexSums.hC_sum_right, _root_.ReciprocityTheory.ChartRestriction.G.FD.IsotropicIndexSums.hC_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_smul_right, _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_smul_right]
      have h := hE (Pi.single k 1)
      have hs : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ (Pi.single k (1 : E)) = fun j => if k = j then (1 : ℂ) else 0 := by
        funext j
        by_cases hkj : k = j
        · subst hkj; simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb]
        · simp [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb, Pi.single_apply, hkj, Ne.symm hkj]
      rw [hs] at h
      rw [h]
      ring
    obtain ⟨u, hu⟩ : ∃ u, (a : Matrix (Fin r) (Fin r) E).map τ *ᵥ u =
        _root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x' ⟨τ, hτ'⟩) ⟨0, hr⟩ := by
      refine ⟨((a⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ *ᵥ
        _root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x' ⟨τ, hτ'⟩) ⟨0, hr⟩, ?_⟩
      rw [Matrix.mulVec_mulVec, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        Units.mul_inv, map_one, Matrix.one_mulVec]
    have k1 := hC (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩)
    have k2 := hiso τ u (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩)
    rw [hu] at k2
    have k3 := hC u
    rw [hu] at k3
    have k4 := _root_.ReciprocityTheory.ChartRestriction.G.FD.hC_symm τ X.Gm X.Gm_herm u (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩)
    have k5 : _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X.Gm u (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩) =
        -(A σ (X.p0 - 1) (X.p0 - 1) * _root_.ReciprocityTheory.ChartRestriction.G.FD.hermC τ X.Gm (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩)
          (_root_.ReciprocityTheory.ChartRestriction.G.FD.col (_root_.ReciprocityTheory.ChartRestriction.G.FD.mat x ⟨τ, hτ⟩) ⟨0, hr⟩)) := by
      linear_combination k2 - k1
    rw [k4, k5] at k3
    have hd := hermC_first_col_self_re_pos X hx ⟨τ, hτ⟩ hp0 hr
    have hd' := hermC_first_col_self_re_pos X' hx' ⟨τ, hτ'⟩ (hp ▸ hp0) hr
    simp only at hd hd'
    rw [k3] at hd'
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hd'
    nlinarith [Complex.normSq_nonneg (A σ (X.p0 - 1) (X.p0 - 1)), Complex.normSq_apply (A σ (X.p0 - 1) (X.p0 - 1)),
      sq_nonneg (A σ (X.p0 - 1) (X.p0 - 1)).re, sq_nonneg (A σ (X.p0 - 1) (X.p0 - 1)).im]
end _root_.GlobalTheory.AntiIsom
end GlobalTheory.AntiIsom
