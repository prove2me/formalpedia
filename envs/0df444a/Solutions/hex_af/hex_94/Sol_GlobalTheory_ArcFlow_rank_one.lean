-- Prove2me | solution 1 for GlobalTheory.ArcFlow.rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:12:27.52564+00:00
-- url     : https://prove2.me/submissions/9cb7548c-9d95-4c77-af5d-7d9888fd5d0c

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfTraceLattice
import Theorems.hex_04.hex_18.Thm_GlobalTheory_ArcFlow_trace_cc
import Theorems.hex_a0.hex_0c.Thm_GlobalTheory_ArcFlow_eq_zero_of_trace_mul
import Theorems.hex_21.hex_73.Thm_GlobalTheory_ArcFlow_map_cc
import Theorems.hex_03.hex_cc.Thm_GlobalTheory_ArcFlow_re_nonneg_of_trace
import Theorems.hex_92.hex_05.Thm_GlobalTheory_ArcFlow_cross_eq
import Theorems.hex_80.hex_14.Thm_GlobalTheory_ArcFlow_eq_zero_of_herm_lattice
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_ArcFlow_eq_zero_of_trace_lattice
import Theorems.hex_72.hex_73.Thm_GlobalTheory_ArcFlow_transvMat_mulVec
import Theorems.hex_06.hex_09.Thm_GlobalTheory_ArcFlow_pairE_eq
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_db.hex_cf.Thm_GlobalTheory_ArcQ_pairE_properties
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_25.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_conj
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_6d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_left
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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



set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.ArcFlow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)
variable {La Y : Type} [AddCommGroup La] [Module (𝓞 E) La] [AddCommGroup Y] [Module (𝓞 E) Y]
  (φ : La ≃ₗ[𝓞 E] X.Λ) (EF : LinearMap.BilinForm ℤ La)
  (iso : ∀ a b, ((EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ a : Fin r → E) (φ b)))
  (y : La →ₗ[𝓞 E] Y)
include iso
namespace GlobalTheory.ArcFlow
theorem _root_.solution [Module.Finite ℤ Y] (hY : Module.finrank (𝓞 E) Y = 1) (hκ : X.κ0 = 2 * X.ξ0)
    (hy : Function.Surjective y) (be : LinearMap.BilinForm ℤ Y) (hsym : ∀ a b, be a b = be b a)
    (hpos : ∀ a, a ≠ 0 → 0 < be a a) (nn : La →ₗ[𝓞 E] La) (hnn : ∀ v v', -EF (nn v) v' = be (y v) (y v'))
    (hrep : ∀ η : Module.Dual ℤ Y, ∃ t, ∀ v, -EF t v = η (y v))
    (ξ : Module.Dual ℤ Y) (hξ : ξ ≠ 0) (t : La) (ht : ∀ v, -EF t v = ξ (y v)) (hyt : y t = 0) :
    ∃ sE : E, X.IsIso (φ t : Fin r → E) ∧ IsBePar ξ be sE ∧ (∀ τ : E →+* ℂ, 0 < (τ sE).re) ∧
      (∀ (N : ℕ) (s : E), LevelPar ξ N s → ∀ v ∈ X.Λ, ∃ u ∈ X.Λ,
        (transvMat X.Gm (φ t : Fin r → E) (s * X.κ0)).mulVec v - v = (N : E) • u) ∧
      ∀ v, (φ (nn v) : Fin r → E) =
        (-(sE * X.κ0 * herm X.Gm (φ v : Fin r → E) (φ t))) • (φ t : Fin r → E) := by
  obtain ⟨p1, p2, p3, -⟩ := pairE_properties E Y ξ
  have hp := pairE_eq X φ EF iso y t ξ ht
  have hpn : ∀ v v', pairE (be (y v)) (y v') = -X.ξ0 * herm X.Gm (φ v' : Fin r → E) (φ (nn v)) :=
    fun v => pairE_eq X φ EF iso y (nn v) (be (y v)) (hnn v)
  have hξ0 := X.ξ0_ne
  have hc0 := X.ξ0_im
  have hcj := herm_conj X.Gm X.Gm_herm
  have hΛ : ∀ w ∈ X.Λ, ∃ v, (φ v : Fin r → E) = w := fun w hw => ⟨φ.symm ⟨w, hw⟩, by simp⟩
  have hsm : ∀ (β : 𝓞 E) v, (φ (β • v) : Fin r → E) = (β : E) • (φ v : Fin r → E) := fun β v => by
    rw [map_smul]; rfl
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ξ (y v₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (LinearMap.ext fun x => by obtain ⟨v, rfl⟩ := hy x; exact h v)
  have hp₀ : pairE (E := E) ξ (y v₀) ≠ 0 := fun h => by
    have := p3 (y v₀)
    rw [h, map_zero] at this
    exact hv₀ (by exact_mod_cast this.symm)
  set ξ' : Fin r → E := (φ t).1 with hξ'
  have hh₀ : herm X.Gm (φ v₀ : Fin r → E) ξ' ≠ 0 := fun h => hp₀ (by rw [hp, h, mul_zero])
  have hh₀' : herm X.Gm ξ' (φ v₀ : Fin r → E) ≠ 0 := by rw [← hcj]; simpa using hh₀
  have hskew : ∀ v v', herm X.Gm (φ (nn v) : Fin r → E) (φ v') = -herm X.Gm (φ v : Fin r → E) (φ (nn v')) := by
    intro v v'
    have : X.ξ0 * (herm X.Gm (φ (nn v) : Fin r → E) (φ v') + herm X.Gm (φ v : Fin r → E) (φ (nn v'))) = 0 := by
      refine eq_zero_of_trace_mul _ fun β => ?_
      have e1 : ((EF (nn (β • v)) v' : ℤ) : ℚ) = EF (nn v') (β • v) := by
        have := (hnn (β • v) v').trans ((hsym _ _).trans (hnn v' (β • v)).symm)
        exact_mod_cast neg_injective this
      rw [iso, iso, ← trace_cc (-X.ξ0 * herm X.Gm (φ (nn v') : Fin r → E) _), cc_mul, cc_neg, hc0, hcj,
        map_smul nn, hsm, hsm, herm_smul_left, herm_smul_left, ← sub_eq_zero, ← map_sub] at e1
      rw [← neg_eq_zero, ← map_neg, ← e1]
      congr 1; ring
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hξ0)
  have hmul : ∀ v, (φ (nn v) : Fin r → E) =
      (herm X.Gm (φ (nn v) : Fin r → E) (φ v₀) / herm X.Gm ξ' (φ v₀)) • ξ' := by
    intro v
    rw [← sub_eq_zero]
    refine eq_zero_of_herm_lattice X _ fun w hw => ?_
    obtain ⟨v', rfl⟩ := hΛ w hw
    have e := cross_eq (E := E) hY (be (y v)) ξ (y v') (y v₀)
    rw [hpn, hpn, hp, hp] at e
    have e' := congrArg cc e
    simp only [cc_mul, cc_neg, hc0, hcj, neg_neg] at e'
    rw [herm_sub_left, herm_smul_left]
    field_simp
    apply mul_left_cancel₀ (mul_ne_zero hξ0 hξ0)
    linear_combination e'
  obtain ⟨α, hα⟩ : ∃ α : E, ∀ v, (φ (nn v) : Fin r → E) = (α * herm X.Gm (φ v : Fin r → E) ξ') • ξ' := by
    refine ⟨-cc (herm X.Gm (φ (nn v₀) : Fin r → E) (φ v₀) / herm X.Gm ξ' (φ v₀)) / herm X.Gm ξ' (φ v₀),
      fun v => ?_⟩
    rw [hmul v, hskew v v₀]
    conv_lhs => rw [hmul v₀, herm_smul_right]
    congr 1; ring
  have hαc : cc α = -α := by
    have e := hskew v₀ v₀
    rw [hα, herm_smul_left, herm_smul_right, cc_mul, hcj] at e
    apply mul_left_cancel₀ (mul_ne_zero hh₀ hh₀')
    linear_combination e
  have hκ0 : X.κ0 ≠ 0 := by rw [hκ]; exact mul_ne_zero two_ne_zero hξ0
  have hcc2 : cc (2 : E) = 2 := by exact_mod_cast cc_natCast (E := E) 2
  have hsc : cc (-α / X.κ0) = -α / X.κ0 := by
    rw [div_eq_mul_inv, cc_mul, cc_neg, hαc, cc_inv, hκ, cc_mul, hcc2, hc0]
    field_simp
  have htr : ∀ (s : E) v v', Algebra.trace ℚ E (2 * s * pairE ξ (y v) * cc (pairE ξ (y v'))) =
      Algebra.trace ℚ E (-X.ξ0 * herm X.Gm ((s * X.κ0 * herm X.Gm (φ v : Fin r → E) ξ') • ξ') (φ v')) := by
    intro s v v'
    rw [hp, hp, cc_mul, cc_neg, hc0, hcj, herm_smul_left, hκ]
    congr 1; ring
  have hbe : IsBePar ξ be (-α / X.κ0) := by
    refine ⟨hsc, fun x x' => ?_⟩
    obtain ⟨v, rfl⟩ := hy x
    obtain ⟨v', rfl⟩ := hy x'
    rw [htr, ← hnn, Int.cast_neg, iso, hα v, ← map_neg, herm_smul_left, herm_smul_left]
    congr 1; field_simp
  refine ⟨-α / X.κ0, ⟨(φ t).2, ?_, fun h => hh₀ ?_⟩, hbe, fun τ => ?_, fun N s hs w hw => ?_, fun v => ?_⟩
  · have e := hp t
    have h0 : pairE (E := E) ξ (0 : Y) = 0 := by simpa using p1 0 0
    rw [hyt, h0] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (neg_ne_zero.2 hξ0)
  · rw [h]; simp [herm]
  · set sE := -α / X.κ0
    have hs0 : sE ≠ 0 := fun h => by
      have e := hbe.2 (y v₀) (y v₀)
      have := hpos (y v₀) fun h => hv₀ (by rw [h, map_zero])
      rw [h] at e
      simp only [mul_zero, zero_mul, map_zero] at e
      have e' : be (y v₀) (y v₀) = 0 := by exact_mod_cast e.symm
      omega
    have h1 := re_nonneg_of_trace (2 * sE * pairE ξ (y v₀) * cc (pairE ξ (y v₀))) (fun a => by
      have e := hbe.2 (a • y v₀) (a • y v₀)
      rw [p1, cc_mul] at e
      have h2 : (0 : ℤ) ≤ be (a • y v₀) (a • y v₀) := by
        by_cases h : a • y v₀ = 0
        · simp [h]
        · exact (hpos _ h).le
      have h3 : (0 : ℚ) ≤ (be (a • y v₀) (a • y v₀) : ℤ) := by exact_mod_cast h2
      rw [← e] at h3
      refine h3.trans_eq ?_
      congr 1; ring) τ
    have him : (τ sE).im = 0 := by
      have := map_cc τ sE
      rw [hsc] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have hre : (τ sE).re ≠ 0 := fun h => hs0 (τ.injective (by rw [map_zero]; exact Complex.ext h him))
    have hn : 0 < Complex.normSq (τ (pairE ξ (y v₀))) := Complex.normSq_pos.2 ((map_ne_zero τ).2 hp₀)
    rw [map_mul, map_mul, map_mul, map_cc, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, map_ofNat] at h1
    have h4 : ((2 : ℂ) * τ sE).re = 2 * (τ sE).re := by simp
    rw [h4] at h1
    have : 0 ≤ (τ sE).re := by
      by_contra hh
      push Not at hh
      nlinarith
    exact lt_of_le_of_ne this hre.symm
  · obtain ⟨v, rfl⟩ := hΛ w hw
    obtain ⟨η, hη⟩ : ∃ η : Module.Dual ℤ Y, ∀ x,
        Algebra.trace ℚ E (2 * s * pairE ξ (y v) * cc (pairE ξ x)) = (N : ℚ) * η x := by
      by_cases hN : N = 0
      · refine ⟨0, fun x => ?_⟩
        obtain ⟨m, hm⟩ := hs.2 (y v) x
        rw [hm, hN]; simp
      · choose m hm using hs.2 (y v)
        have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
        refine ⟨(AddMonoidHom.mk' m fun a b => ?_).toIntLinearMap, hm⟩
        have e := hm (a + b)
        rw [p2, cc_add, mul_add, map_add, hm, hm, ← mul_add] at e
        exact_mod_cast (mul_left_cancel₀ hN' e).symm
    obtain ⟨t', ht'⟩ := hrep η
    refine ⟨-(φ t' : Fin r → E), X.Λ.neg_mem (φ t').2, ?_⟩
    rw [transvMat_mulVec, ← sub_eq_zero]
    refine eq_zero_of_trace_lattice X _ fun w hw => ?_
    obtain ⟨v', rfl⟩ := hΛ w hw
    have e := hη (y v')
    rw [htr, ← ht', Int.cast_neg, iso, ← map_neg, ← nsmul_eq_mul, ← map_nsmul, ← sub_eq_zero, ← map_sub] at e
    rw [← neg_eq_zero, ← map_neg, ← e, herm_sub_left, smul_neg, ← neg_smul, herm_smul_left X.Gm (-(N : E))]
    congr 1; rw [nsmul_eq_mul]; ring
  · rw [hα v]
    congr 1; field_simp
end GlobalTheory.ArcFlow
