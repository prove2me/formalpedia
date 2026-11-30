-- Prove2me | solution 1 for GlobalTheory.CM.RankOne.re_pos_of_trace_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:59:12.731799+00:00
-- url     : https://prove2.me/submissions/b2f55484-f9eb-45d5-97d6-debd9dcfcd1b

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinrankEqOfInjectiveOfSpan
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_78.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealTraceFormRankOne
import Theorems.hex_16.hex_69.Thm_GlobalTheory_CM_RankOne_trace_eq_sum
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.RankOne
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
namespace GlobalTheory.CM.RankOne
theorem _root_.solution {β : E} (hβ : IsCMField.complexConj E β = β) (hβ0 : β ≠ 0)
    (h : ∀ x : E, x ≠ 0 → 0 < Algebra.trace ℚ E (β * x * IsCMField.complexConj E x)) (τ : E →+* ℂ) :
    0 < (τ β).re := by
  classical
  have him : ∀ σ : E →+* ℂ, (σ β).im = 0 := fun σ => by
    rw [← Complex.conj_eq_iff_im, ← IsCMField.complexEmbedding_complexConj, hβ]
  have hne : (τ β).re ≠ 0 := fun e => (map_ne_zero τ).2 hβ0 (Complex.ext e (him τ))
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hne.symm
  obtain ⟨a, ha, hb⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := fun v : InfinitePlace E => v.1) (fun v => v.isNontrivial)
    (fun _ _ h => (InfinitePlace.eq_iff_isEquiv (K := E)).not.mp h) (InfinitePlace.mk τ)
  replace ha : 1 < ‖τ a‖ := ha
  replace hb : ∀ σ : E →+* ℂ, InfinitePlace.mk σ ≠ InfinitePlace.mk τ → ‖σ a‖ < 1 := fun σ hσ => hb _ hσ
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have h1 : ∀ n : ℕ, 0 < ∑ σ : E →+* ℂ, (σ β).re * (‖σ a‖ ^ 2) ^ n := fun n => by
    have h2 := congrArg Complex.re (trace_eq_sum (Ω := ℂ) (by rw [Nat.card_eq_fintype_card, Embeddings.card])
      (β * a ^ n * IsCMField.complexConj E (a ^ n)))
    have h3 : (0 : ℝ) < (Algebra.trace ℚ E (β * a ^ n * IsCMField.complexConj E (a ^ n)) : ℚ) := by
      exact_mod_cast h _ (pow_ne_zero n ha0)
    rw [Complex.ratCast_re, Complex.re_sum] at h2
    rw [h2] at h3
    convert h3 using 2 with σ
    rw [map_mul, map_mul, IsCMField.complexEmbedding_complexConj, _root_.mul_assoc, Complex.mul_conj,
      Complex.re_mul_ofReal, map_pow, map_pow, Complex.normSq_eq_norm_sq]
  let g : (E →+* ℂ) → ℕ → ℝ := fun σ n =>
    if InfinitePlace.mk σ = InfinitePlace.mk τ then (τ β).re else (σ β).re * (‖σ a‖ ^ 2) ^ n
  have h2 : ∀ n, 0 ≤ ∑ σ, g σ n := fun n => (h1 n).le.trans (Finset.sum_le_sum fun σ _ => by
    simp only [g]
    split_ifs with hσ
    · have e1 : ‖σ a‖ = ‖τ a‖ := congrArg (fun v : InfinitePlace E => v a) hσ
      have e2 : (σ β).re = (τ β).re := by
        rcases InfinitePlace.mk_eq_iff.1 hσ with rfl | rfl
        · rfl
        · simp
      rw [e1, e2]
      have e3 : 1 ≤ (‖τ a‖ ^ 2) ^ n := one_le_pow₀ (one_le_pow₀ ha.le)
      nlinarith
    · exact le_rfl)
  have h3 : Filter.Tendsto (fun n => ∑ σ, g σ n) Filter.atTop
      (nhds (∑ σ : E →+* ℂ, if InfinitePlace.mk σ = InfinitePlace.mk τ then (τ β).re else 0)) := by
    refine tendsto_finset_sum _ fun σ _ => ?_
    simp only [g]
    split_ifs with hσ
    · exact tendsto_const_nhds
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ‖σ a‖)
        (pow_lt_one₀ (norm_nonneg _) (hb σ hσ) two_ne_zero)).const_mul (σ β).re
  refine absurd (ge_of_tendsto' h3 h2) (not_le.2 ?_)
  refine (Finset.sum_lt_sum (g := fun _ => 0) (fun σ _ => ?_) ⟨τ, Finset.mem_univ _, ?_⟩).trans_eq (by simp)
  · split_ifs
    · exact hneg.le
    · exact le_rfl
  · simpa using hneg
end GlobalTheory.CM.RankOne
