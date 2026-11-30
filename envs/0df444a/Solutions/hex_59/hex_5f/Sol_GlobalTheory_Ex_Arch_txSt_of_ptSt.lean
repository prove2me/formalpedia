-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.txSt_of_ptSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:59:57.926128+00:00
-- url     : https://prove2.me/submissions/48b359b3-05c6-4ca9-8b3f-acfde3adf77b

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
import Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
import Theorems.hex_d0.hex_3f.Thm_GlobalTheory_Ex_Arch_Dict_tx_mulq
import Theorems.hex_8a.hex_bb.Thm_GlobalTheory_Ex_Arch_Dict_tx_isPt_pow
import Theorems.hex_2e.hex_22.Thm_GlobalTheory_Ex_Arch_Dict_tx_vt
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_Ex_Arch_Dict_tx_wQ
import Theorems.hex_68.hex_f2.Thm_GlobalTheory_Ex_Arch_IsPrim_tx_sign
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_e3.hex_77.Thm_GlobalTheory_AnArc_ah_ne_zero
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_AnArc_e_mul_intCast
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_96.hex_0d.Thm_GlobalTheory_Ex_NumD_twist_txT
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O}
namespace GlobalTheory.Ex.Arch
theorem _root_.solution (h : PtSt) : TxSt := by
  intro O _ _ N B d w₀ hw k β hβ m hm ho w u hu la p hp x
  obtain ⟨t, ht⟩ := ho.pow (n := 2)
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ho.pos.ne'
  have hQ := d.tx_wQ ht hp
  have hv := d.tx_vt (d.tx_isPt_pow h hp.2 m) x
  have hq := congrArg Units.val (d.tx_mulq (((m ^ 2 : ℕ) : ℂ)⁻¹ • B.P0 la).2 m)
  have hmm : (m : ℂ) • ((m ^ 2 : ℕ) : ℂ)⁻¹ • B.P0 la = (m : ℂ)⁻¹ • B.P0 la := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp
  rw [← Prod.smul_snd (m : ℂ), hmm] at hq
  rw [hmm] at hv
  rw [hw.tx_sign, mul_right_comm _ (B.ah _ _), mul_left_inj' (B.ah_ne_zero _ _), mul_assoc, ← Complex.exp_nat_mul,
    ← Complex.exp_add] at hQ
  have hterm : B.term 1 0 d.th x ((m : ℂ)⁻¹ • B.Pw w la) =
      B.term 1 0 d.th x ((m : ℂ)⁻¹ • B.P0 la) * eTwoPi ((m : ℂ)⁻¹ * (w * B.be la.y x)) := by
    have e1 : ((m : ℂ)⁻¹ • B.Pw w la).1 (0 + 1 • x) =
        ((m : ℂ)⁻¹ • B.P0 la).1 (0 + 1 • x) + (m : ℂ)⁻¹ * (w * B.be la.y x) := by
      simp only [zero_add, one_smul, Prod.smul_fst, AddMonoidHom.smul_apply, smul_eq_mul, AnArc.Pw_fst_apply,
        AnArc.degeneratingTori_basePeriodMap_fst_apply]
      ring
    have e2 : ((m : ℂ)⁻¹ • B.Pw w la).2 = ((m : ℂ)⁻¹ • B.P0 la).2 := by
      rw [Prod.smul_snd, Prod.smul_snd, AnArc.Pw_snd, AnArc.degeneratingTori_basePeriodMap_snd]
    rw [AnArc.term, AnArc.term, e1, e2, AnArc.e_add]
    ring
  have hlin : lin B la (B.Pw w la) = lin B la (B.P0 la) - 2 * Real.pi * Complex.I * (w * B.be la.y la.y) := by
    simp only [lin, AnArc.Pw_fst_apply, AnArc.degeneratingTori_basePeriodMap_fst_apply, AnArc.Pw_snd, AnArc.degeneratingTori_basePeriodMap_snd]
    ring
  obtain ⟨c, hc⟩ : (2 * (m : ℤ) ^ 2) ∣ β.be (d.eX la.y + m • d.eX x) (d.eX la.y + m • d.eX x) :=
    (mul_dvd_mul_left 2 (by exact_mod_cast hm)).trans (β.dvd _ _)
  have hc' : 2 * (m : ℤ) ^ 2 * c = B.be la.y la.y + 2 * m * B.be la.y x + m ^ 2 * (2 * B.q x) := by
    rw [← hc, ← map_nsmul, ← map_add, ← hβ, B.two_mul_q]
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul, B.be_symm x la.y]
    ring
  replace hc' : (c : ℂ) = (B.be la.y la.y + 2 * m * B.be la.y x + m ^ 2 * (2 * B.q x)) / (2 * m ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero _ m0)), mul_comm]
    exact_mod_cast hc'
  have ht' : (t : ℂ) = (m ^ 2 - 1) / 2 := by
    have : (m : ℂ) ^ 2 = 2 * t + 1 := by exact_mod_cast ht
    rw [this]; ring
  have key : eTwoPi (w * c) * Complex.exp (-(lin B la (B.P0 la) / 2) + t * (lin B la (B.P0 la) / (m ^ 2 : ℕ))) =
      Complex.exp (-(lin B la (B.Pw w la) / (2 * (m : ℂ) ^ 2))) * eTwoPi ((m : ℂ)⁻¹ * (w * B.be la.y x)) *
        eTwoPi (w * B.exponent 1 0 x) := by
    simp only [eTwoPi, ← Complex.exp_add, hlin, hc', ht', AnArc.exponent, map_zero]
    congr 1
    push_cast
    field_simp
    ring
  have m0' : (2 * (m : ℤ) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.2 ho.pos.ne'))
  rw [N.twist_txT β u m hm ho, hp.1, hc, Int.mul_ediv_cancel_left _ m0', Units.val_zpow_eq_zpow_val, hu,
    ← AnArc.e_mul_intCast, NumD.txT, hv, hterm, hp.2.1, ← hq, Units.val_div_eq_div_val, Units.val_mul,
    Units.val_pow_eq_pow_val]
  have hmq := (mulq N.θ N.σ m (d.ex (((m ^ 2 : ℕ) : ℂ)⁻¹ • B.P0 la).2)).ne_zero
  linear_combination (eTwoPi (w * c) * B.term 1 0 d.th x ((m : ℂ)⁻¹ • B.P0 la)) * hQ +
    (-1) ^ B.EF la (w₀ • la) * B.term 1 0 d.th x ((m : ℂ)⁻¹ • B.P0 la) * key +
    eTwoPi (w * c) * B.term 1 0 d.th x ((m : ℂ)⁻¹ • B.P0 la) * N.wQ p *
      (d.fr (((m ^ 2 : ℕ) : ℂ)⁻¹ • B.P0 la).2 : ℂ) ^ m ^ 2 * inv_mul_cancel₀ hmq
end GlobalTheory.Ex.Arch
