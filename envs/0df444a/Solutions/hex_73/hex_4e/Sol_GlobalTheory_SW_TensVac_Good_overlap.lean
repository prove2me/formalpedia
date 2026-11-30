-- Prove2me | solution 1 for GlobalTheory.SW.TensVac.Good.overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:06:05.303727+00:00
-- url     : https://prove2.me/submissions/792d2d01-0bdb-4a50-b779-c7d2b546984a

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_75.hex_25.Thm_GlobalTheory_SW_TensVac_ip_conj
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_SW_TensVac_ip_smul_right
import Theorems.hex_69.hex_ee.Thm_GlobalTheory_SW_TensVac_sum_sb_ip
import Theorems.hex_e1.hex_f8.Thm_GlobalTheory_SW_TensVac_ncard_image_eq
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_71.hex_25.Thm_GlobalTheory_SW_TensVac_rho_zero
import Theorems.hex_ef.hex_c4.Thm_GlobalTheory_SW_TensVac_rho_ip
import Theorems.hex_c2.hex_5b.Thm_GlobalTheory_SW_TensVac_Good_rho_rho
import Theorems.hex_c6.hex_40.Thm_GlobalTheory_SW_TensVac_Good_finite
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_f8.hex_53.Thm_GlobalTheory_SW_TensVac_Good_ip_eq_zero
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
variable (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn
namespace GlobalTheory.SW.TensVac
namespace Good
theorem _root_.solution (hA : Good X w A) (hA' : Good X w A') {v v' : TF n g}
    (hv : IsVac X bas w A v) (hv' : IsVac X bas w A' v') :
    (A'.relIndex A : ℝ) * ‖SW.ip v v'‖ ^ 2 = 1 := by
  have hv's := hv'.1
  have hfin : ((fun y => epsW X w y • heisG X bas y v') '' (A : Set (Matrix (Fin n) (Fin r) E))).Finite :=
    Good.finite idx hs hn hA hv's
  have hinv : ∀ z ∈ A, ∀ ψ, IsSB ψ →
      epsW X w (-z) • heisG X bas (-z) (epsW X w z • heisG X bas z ψ) = ψ := fun z hz ψ hψ => by
    rw [Good.rho_rho idx hs hn hA (neg_mem hz) hz hψ, neg_add_cancel, rho_zero idx hs hn hψ]
  have hstab : ∀ z ∈ A, epsW X w z • heisG X bas z v' = v' ↔ z ∈ A' := by
    intro z hz
    constructor
    · intro h
      by_contra hz'
      have h0 := Good.ip_eq_zero idx hs hn hA' hv' hz'
      rw [h, hv'.2.1] at h0
      exact one_ne_zero h0
    · intro h; exact hv'.2.2 z h
  have hfeq : ∀ a ∈ A, ∀ b ∈ A, (fun y => epsW X w y • heisG X bas y v') a =
      (fun y => epsW X w y • heisG X bas y v') b ↔ -a + b ∈ A' := by
    intro a ha b hb
    simp only
    have hc : -a + b ∈ A := add_mem (neg_mem ha) hb
    constructor
    · intro h
      rw [← hstab _ hc, ← Good.rho_rho idx hs hn hA (neg_mem ha) hb hv's, ← h, hinv a ha v' hv's]
    · intro h
      conv_rhs => rw [show b = a + (-a + b) by abel]
      rw [← Good.rho_rho idx hs hn hA ha hc hv's, hv'.2.2 _ h]
  set T := hfin.toFinset with hT
  have hmemT : ∀ ψ ∈ T, IsSB ψ := by
    intro ψ hψ
    rw [hT, Set.Finite.mem_toFinset] at hψ
    obtain ⟨y, -, rfl⟩ := hψ
    exact rho_sb idx hs hn y hv's
  have horth : ∀ χ ∈ T, ∀ ψ ∈ T, SW.ip χ ψ = if χ = ψ then 1 else 0 := by
    intro χ hχ ψ hψ
    rw [hT, Set.Finite.mem_toFinset] at hχ hψ
    obtain ⟨b, hb, rfl⟩ := hχ
    obtain ⟨a, ha, rfl⟩ := hψ
    have hb' := rho_sb idx hs hn b hv's (w := w)
    have ha' := rho_sb idx hs hn a hv's (w := w)
    rw [← rho_ip idx hs hn (-a) hb' ha', hinv a ha v' hv's,
      Good.rho_rho idx hs hn hA (neg_mem ha) hb hv's]
    have hc : -a + b ∈ A := add_mem (neg_mem ha) hb
    by_cases h : -a + b ∈ A'
    · rw [hv'.2.2 _ h, hv'.2.1, if_pos (((hfeq a ha b hb).2 h).symm)]
    · rw [Good.ip_eq_zero idx hs hn hA' hv' h, if_neg]
      intro he
      exact h ((hfeq a ha b hb).1 he.symm)
  obtain ⟨hS, -⟩ := sum_sb_ip T hmemT hv's
  have hSψ : ∀ ψ ∈ T, SW.ip (∑ χ ∈ T, χ) ψ = 1 := by
    intro ψ hψ
    rw [(sum_sb_ip T hmemT (hmemT ψ hψ)).2, Finset.sum_congr rfl fun χ hχ => horth χ hχ ψ hψ,
      Finset.sum_ite_eq', if_pos hψ]
  have hSS : SW.ip (∑ χ ∈ T, χ) (∑ χ ∈ T, χ) = T.card := by
    rw [(sum_sb_ip T hmemT hS).2, Finset.sum_congr rfl fun ψ hψ => by
      rw [ip_conj hS (hmemT ψ hψ), hSψ ψ hψ, map_one], Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (T.card : ℂ) ≠ 0 := by
    have h0 : v' ∈ T := by
      rw [hT, Set.Finite.mem_toFinset]; exact ⟨0, zero_mem A, rho_zero idx hs hn hv's⟩
    exact_mod_cast (Finset.card_pos.2 ⟨v', h0⟩).ne'
  have hproj : projA X bas w A v' = ((T.card : ℂ))⁻¹ • ∑ ψ ∈ T, ψ := by
    rw [projA, finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]
  have hP := (Good.proj idx hs hn hA hv's hv).2
  have e1 := congrArg (fun ψ => SW.ip ψ ψ) hP
  rw [hproj, ip_smul_left _ hS (sb_smul _ hS), ip_smul_right _ hS hS, hSS,
    ip_smul_left _ hv.1 (sb_smul _ hv.1), ip_smul_right _ hv.1 hv.1, hv.2.1] at e1
  have e2 : SW.ip v' v * conj (SW.ip v' v) = ((T.card : ℂ))⁻¹ := by
    have : conj ((T.card : ℂ)⁻¹) = (T.card : ℂ)⁻¹ := by simp
    rw [this, inv_mul_cancel₀ hcard, mul_one, mul_one] at e1
    exact e1.symm
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at e2
  have e3 : ‖SW.ip v' v‖ ^ 2 = ((T.card : ℝ))⁻¹ := Complex.ofReal_injective (by rw [e2]; simp)
  have hcr : (T.card : ℝ) ≠ 0 := by exact_mod_cast hcard
  rw [← ncard_image_eq _ hfeq, Set.ncard_eq_toFinset_card _ hfin, ← hT, ip_conj hv's hv.1,
    Complex.norm_conj, e3, mul_inv_cancel₀ hcr]
end Good
end GlobalTheory.SW.TensVac
