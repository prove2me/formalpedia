-- Prove2me | solution 1 for GlobalTheory.CM.FamPairing.polarise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:36.910849+00:00
-- url     : https://prove2.me/submissions/268f0470-f845-41be-8deb-3c0a215c86c1

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingMul
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_51.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplexStatement
import Definitions.hex_88.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LambdaBundleIsoOfWeilPairingCompatibleStatement
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplex
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_add_left
import Theorems.hex_c6.hex_08.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_add_right
import Theorems.hex_bb.hex_8e.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_smul_left
import Theorems.hex_e9.hex_36.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_smul_right
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_37.hex_61.Thm_GlobalTheory_EigenNorm_conj_eq_neg_of_sq
import Theorems.hex_1f.hex_2a.Thm_GlobalTheory_EigenNorm_hermForm_add_left
import Theorems.hex_5d.hex_88.Thm_GlobalTheory_EigenNorm_hermForm_add_right
import Theorems.hex_fb.hex_3b.Thm_GlobalTheory_EigenNorm_hermForm_smul_left
import Theorems.hex_f6.hex_a8.Thm_GlobalTheory_EigenNorm_hermForm_smul_right
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
namespace GlobalTheory.CM.FamPairing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
private theorem strictAnti_lt_of_succ_lt (D : Datum H) (u v : D.La) : D.EF u v = -D.EF v u := by
  have h := D.alt (u + v)
  simp only [map_add, LinearMap.add_apply, D.alt u, D.alt v] at h
  omega
private theorem ef_w0_smul_left_swap (D : Datum H) (u y : D.La) :
    D.EF (H.w0 • y) u = D.EF (H.w0 • u) y - D.EF u y := by
  have h1 : D.EF (H.w0 • u) y = D.EF u y - D.EF u (H.w0 • y) := by
    rw [D.adj, HostModel.cmHost_bar_halfIntegerGenerator, sub_smul, one_smul, map_sub]
  rw [strictAnti_lt_of_succ_lt D (H.w0 • y) u]
  omega
private theorem ef_rt_smul_right (D : Datum H) (u v : D.La) :
    D.EF u (H.rt • v) = 2 * D.EF u (H.w0 • v) - D.EF u v := by
  have hrt : H.rt = 2 * H.w0 - 1 := by linear_combination -H.two_weight_eq_one_add_root
  rw [hrt, sub_smul, one_smul, mul_smul, two_smul, map_sub, map_add]
  ring
private theorem four_mul_ef_w0_smul_w0_smul (D : Datum H) (u v : D.La) :
    4 * D.EF (H.w0 • u) (H.w0 • v) = (1 + H.d) * D.EF u v := by
  have key : ((4 : ℕ) : 𝓞 E) * ((1 - H.w0) * H.w0) = ((1 + H.d : ℕ) : 𝓞 E) := by
    push_cast
    linear_combination (-(2 * H.w0 - 1 + H.rt)) * H.two_weight_eq_one_add_root - H.rt_sq
  have e1 : D.EF (H.w0 • u) (H.w0 • v) = D.EF u (((1 - H.w0) * H.w0) • v) := by
    rw [D.adj, HostModel.cmHost_bar_halfIntegerGenerator, smul_smul]
  have e2 : D.EF u ((((4 : ℕ) : 𝓞 E) * ((1 - H.w0) * H.w0)) • v) =
      4 * D.EF u (((1 - H.w0) * H.w0) • v) := by
    rw [mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]
    norm_num
  have e3 : D.EF u (((1 + H.d : ℕ) : 𝓞 E) • v) = (1 + H.d) * D.EF u v := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  rw [e1, ← e2, key, e3]
end GlobalTheory.CM.FamPairing
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamPairing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.FamPairing
theorem _root_.solution (D : Datum H) (L : Submodule (𝓞 E) D.La) {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (ω c : ℂ)
    (hω : (2 * ω - 1) ^ 2 = -(H.d : ℂ)) (x : L → (Fin g → ℂ)) (hadd : ∀ a b, x (a + b) = x a + x b)
    (hrt : ∀ a, x (H.rt • a) = (2 * ω - 1) • x a)
    (hq : ∀ a : L, hermForm Hm (x a) (x a) = (D.EF (H.w0 • (a : D.La)) a : ℂ) * c) (a b : L) :
    hermForm Hm (x a) (x b) =
      (((D.EF (H.w0 • (a : D.La)) b : ℂ) - D.EF a b) + (D.EF a b : ℂ) * ω) * c := by
  have hd : H.d ≠ 0 := H.d_prime.ne_zero
  have hdC : (H.d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hconj : starRingEnd ℂ (2 * ω - 1) = -(2 * ω - 1) := GlobalTheory.EigenNorm.conj_eq_neg_of_sq hd hω
  have S1 : ∀ p q : L, hermForm Hm (x p) (x q) + hermForm Hm (x q) (x p) =
      ((D.EF (H.w0 • (p : D.La)) q : ℂ) + (D.EF (H.w0 • (q : D.La)) p : ℂ)) * c := by
    intro p q
    have h := hq (p + q)
    have hp := hq p
    have hq' := hq q
    rw [hadd, GlobalTheory.EigenNorm.hermForm_add_left, GlobalTheory.EigenNorm.hermForm_add_right,
      GlobalTheory.EigenNorm.hermForm_add_right] at h
    simp only [Submodule.coe_add, smul_add, map_add, LinearMap.add_apply, Int.cast_add] at h
    linear_combination h - hp - hq'
  have Sab := S1 a b
  have Sarb := S1 a (H.rt • b)
  rw [hrt, GlobalTheory.EigenNorm.hermForm_smul_right, GlobalTheory.EigenNorm.hermForm_smul_left, hconj] at Sarb
  set A : ℤ := D.EF (H.w0 • (a : D.La)) b with hA
  set Ee : ℤ := D.EF (a : D.La) b with hE
  set W : ℤ := D.EF (H.w0 • (a : D.La)) (H.w0 • (b : D.La)) with hW
  have g1 : ((D.EF (H.w0 • (b : D.La)) a : ℤ) : ℂ) = (A : ℂ) - Ee := by
    rw [ef_w0_smul_left_swap]; push_cast; ring
  have g2 : ((D.EF (H.w0 • (a : D.La)) ((H.rt • b : L) : D.La) : ℤ) : ℂ) = 2 * (W : ℂ) - A := by
    rw [Submodule.coe_smul, ef_rt_smul_right]; push_cast; ring
  have g3 : ((D.EF (H.w0 • ((H.rt • b : L) : D.La)) a : ℤ) : ℂ) = 2 * (W : ℂ) + A - Ee := by
    have i1 := ef_w0_smul_left_swap D (a : D.La) (H.rt • (b : D.La))
    have i2 := ef_rt_smul_right D (H.w0 • (a : D.La)) b
    have i3 := ef_rt_smul_right D (a : D.La) b
    have i4 := ef_w0_smul_left_swap D (a : D.La) (b : D.La)
    have i5 := strictAnti_lt_of_succ_lt D (a : D.La) (H.w0 • (b : D.La))
    have hz : D.EF (H.w0 • (H.rt • (b : D.La))) a = 2 * W + A - Ee := by
      linarith [i1, i2, i3, i4, i5, hA, hE, hW]
    rw [Submodule.coe_smul, hz]
    push_cast
    ring
  have g4 : (4 : ℂ) * W = (1 + (H.d : ℂ)) * Ee := by
    have := four_mul_ef_w0_smul_w0_smul D (a : D.La) (b : D.La)
    rw [hW, hE]; exact_mod_cast this
  have key : (2 * (2 * ω - 1)) * (hermForm Hm (x a) (x b) -
      (((A : ℂ) - Ee) + (Ee : ℂ) * ω) * c) = 0 := by
    linear_combination (2 * ω - 1) * Sab - Sarb + (2 * ω - 1) * c * g1 - c * g2 - c * g3 - c * g4 -
      (Ee : ℂ) * c * hω
  have hr0 : (2 * (2 * ω - 1) : ℂ) ≠ 0 := by
    intro h0
    have : (2 * ω - 1) = 0 := by linear_combination h0 / 2
    rw [this] at hω
    exact hdC (by linear_combination hω)
  have := (mul_eq_zero.mp key).resolve_left hr0
  rw [hA, hE] at this
  linear_combination this
end GlobalTheory.CM.FamPairing
