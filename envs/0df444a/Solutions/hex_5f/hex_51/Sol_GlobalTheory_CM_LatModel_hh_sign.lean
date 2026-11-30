-- Prove2me | solution 1 for GlobalTheory.CM.LatModel.hh_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:53:41.394511+00:00
-- url     : https://prove2.me/submissions/1b0e6397-ad60-4777-8951-45dd1b2b6709

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Theorems.hex_26.hex_c9.Thm_GlobalTheory_CM_LatModel_im_mul_form_pos
import Theorems.hex_08.hex_60.Thm_GlobalTheory_CM_CMLat_f_injective
import Theorems.hex_4b.hex_85.Thm_GlobalTheory_CM_exists_type_period
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.LatModel
theorem _root_.solution {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe}
    {p q : ℕ} (Z : CMLat hP p q) (hpq : p + q = D.p + D.q) (j : Fin p ⊕ Fin q) {a : (Z.D₁ j.isLeft).La} (ha : a ≠ 0) :
    0 < (Z.D₁ j.isLeft).EF (Z.hh j • H.w0 • a) a * (Z.D₁ j.isLeft).EF (H.w0 • a) a := by
  have him : H.rt0.im ≠ 0 := by
    intro h
    have e := congrArg Complex.re H.sqrt_neg_disc_sq
    have hd : (0 : ℝ) < H.d := Nat.cast_pos.2 H.d_prime.pos
    simp [pow_two, h] at e
    nlinarith [mul_self_nonneg H.rt0.re]
  have him' : (if j.isLeft then H.rt0 else -H.rt0).im ≠ 0 := by split_ifs <;> simpa using him
  have h1 := im_mul_form_pos hP him' (Z.pure j a) fun e => ha (Z.f_injective hpq j (e.trans (map_zero _).symm))
  rw [← map_smul, Z.form] at h1
  obtain ⟨g₁, ty₁, P₁, ht, hP₁⟩ := exists_type_period (Z.D₁ j.isLeft)
  have h2 : a ∈ PureType.lat hP₁ (if j.isLeft then H.rt0 else -H.rt0) := by
    rcases j with j | j
    · simp only [Sum.isLeft_inl] at ht
      rw [Z.sigP.1, Z.sigP.2] at ht
      exact (CMLat.ofPositive Z.sigP.1 Z.sigP.2 hP₁ ht).pure (.inl 0) a
    · simp only [Sum.isLeft_inr] at ht
      rw [Z.sigM.1, Z.sigM.2] at ht
      exact (CMLat.ofNegative Z.sigM.1 Z.sigM.2 hP₁ ht).pure (.inr 0) a
  have h3 := im_mul_form_pos hP₁ him' h2 ha
  have h4 := mul_pos h1 h3
  have h5 := mul_self_pos.2 him'
  rw [mul_mul_mul_comm] at h4
  exact_mod_cast (pos_iff_pos_of_mul_pos h4).1 h5
end GlobalTheory.CM.LatModel
