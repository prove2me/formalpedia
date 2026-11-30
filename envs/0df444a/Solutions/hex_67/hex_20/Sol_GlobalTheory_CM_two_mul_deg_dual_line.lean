-- Prove2me | solution 1 for GlobalTheory.CM.two_mul_deg_dual_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:54:57.579292+00:00
-- url     : https://prove2.me/submissions/f07bf0b6-b4fa-485e-92b0-a6c5b93b231b

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Definitions.hex_41.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegDualLineCmIdeal
import Theorems.hex_81.hex_b5.Thm_GlobalTheory_CM_deg_ideal_smul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_db.hex_84.Thm_GlobalTheory_conjFrac_ne_zero
import Theorems.hex_74.hex_3e.Thm_GlobalTheory_exists_fractionalIdeal_eq_span_image
import Theorems.hex_bc.hex_dc.Thm_GlobalTheory_log_absNorm_conjFrac
import Theorems.hex_a4.hex_24.Thm_GlobalTheory_meanLog_comp
import Theorems.hex_08.hex_e3.Thm_GlobalTheory_mem_one_fractionalIdeal_iff
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CM
open NumberField Module
open scoped nonZeroDivisors
namespace GlobalTheory.CM
namespace _root_.GlobalTheory.CM
theorem _root_.solution : ∀ (E K V : Type) [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : _root_.ReciprocityTheory.GeometryOfNumbersTheory.HermFam K V)
    (Λ : Submodule (𝓞 K) V) (v : V) (τ : E →+* K) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (β : E) (n : (K →+* ℂ) → ℝ), 𝔞 ≠ 0 → v ≠ 0 → (∀ s, 0 < n s) →
    (∀ s : E →+* ℂ, 0 < (s β).re ∧ (s β).im = 0) →
    (∀ s, (h.form s v v).re = (s (τ β)).re * n s) →
    (∀ z, z ∈ Λ ↔ ∃ t : K, z = t • v ∧ ∀ b ∈ 𝔞, IsIntegral ℤ (t * τ (β * IsCMField.complexConj E b))) →
    2 * _root_.ReciprocityTheory.GeometryOfNumbersTheory.deg h Λ = (2 * Real.log (FractionalIdeal.absNorm 𝔞 : ℚ) +
      Real.log |(Algebra.norm ℚ β : ℚ)|) / Module.finrank ℚ E - _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog K n := by
  intro E K V _ _ _ _ _ _ _ _ _ h Λ v τ 𝔞 β n h𝔞 hv hn hβ hf hΛ
  have hβ0 : β ≠ 0 := by
    rintro rfl
    obtain ⟨s⟩ : Nonempty (E →+* ℂ) := inferInstance
    simpa using (hβ s).1
  set 𝔞' : FractionalIdeal (𝓞 E)⁰ E :=
    FractionalIdeal.spanSingleton (𝓞 E)⁰ β * _root_.GlobalTheory.conjFrac 𝔞 with h𝔞'def
  have h𝔞' : 𝔞' ≠ 0 :=
    mul_ne_zero (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (_root_.GlobalTheory.conjFrac_ne_zero h𝔞)
  obtain ⟨𝔟, h𝔟, h𝔟span, h𝔟log⟩ := _root_.GlobalTheory.exists_fractionalIdeal_eq_span_image τ h𝔞'
  have hm : ∀ s : K →+* ℂ, 0 < (s (τ β)).re * n s := fun s => mul_pos (hβ (s.comp τ)).1 (hn s)
  have hmemΛ : ∀ z, z ∈ Λ ↔ ∃ t : K, z = t • v ∧ t ∈ 𝔟⁻¹ := by
    intro z
    rw [hΛ]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [FractionalIdeal.mem_inv_iff h𝔟]
    constructor
    · intro H y hy
      rw [← FractionalIdeal.mem_coe, h𝔟span] at hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨x, hx, rfl⟩ := hx
        rw [SetLike.mem_coe, h𝔞'def, FractionalIdeal.mem_singleton_mul] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        rw [_root_.GlobalTheory.mem_conjFrac] at hz
        have key := H _ hz
        rw [show _root_.ReciprocityTheory.ChartRestriction.G.FD.cc z = IsCMField.complexConj E z from rfl,
          IsCMField.complexConj_apply_apply] at key
        exact (_root_.GlobalTheory.mem_one_fractionalIdeal_iff).2 key
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add, ← FractionalIdeal.mem_coe]
        rw [← FractionalIdeal.mem_coe] at hx hy
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [mul_smul_comm, ← FractionalIdeal.mem_coe]
        exact Submodule.smul_mem _ a hx
    · intro H b hb
      rw [← _root_.GlobalTheory.mem_one_fractionalIdeal_iff]
      apply H
      rw [← FractionalIdeal.mem_coe, h𝔟span]
      apply Submodule.subset_span
      refine ⟨β * IsCMField.complexConj E b, ?_, rfl⟩
      rw [SetLike.mem_coe, h𝔞'def, FractionalIdeal.mem_singleton_mul]
      exact ⟨IsCMField.complexConj E b, _root_.GlobalTheory.cc_mem_conjFrac.2 hb, rfl⟩
  have hdeg := _root_.GlobalTheory.CM.deg_ideal_smul h Λ hv hm hf (inv_ne_zero h𝔟) hmemΛ
  have hsumE : ∑ s : E →+* ℂ, Real.log (s β).re = Real.log |((Algebra.norm ℚ β : ℚ) : ℝ)| := by
    rw [← Real.log_prod (fun s _ => ne_of_gt (hβ s).1)]
    congr 1
    have hprodC : ((∏ s : E →+* ℂ, (s β).re : ℝ) : ℂ) = (((Algebra.norm ℚ β : ℚ) : ℝ) : ℂ) := by
      push_cast
      have hre : ∀ s : E →+* ℂ, ((s β).re : ℂ) = s β := fun s =>
        Complex.ext (by simp) (by simp [(hβ s).2])
      simp_rw [hre]
      rw [Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ) (fun s => s β) (fun σ => σ β)
        (fun s => rfl), ← Algebra.norm_eq_prod_embeddings ℚ ℂ β]
      simp
    have hprod : (∏ s : E →+* ℂ, (s β).re : ℝ) = ((Algebra.norm ℚ β : ℚ) : ℝ) := by
      exact_mod_cast hprodC
    rw [hprod, abs_of_pos]
    rw [← hprod]
    exact Finset.prod_pos fun s _ => (hβ s).1
  have hM : _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog K (fun s => (s (τ β)).re * n s) =
      Real.log |((Algebra.norm ℚ β : ℚ) : ℝ)| / finrank ℚ E + _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog K n := by
    have hsplit : _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog K (fun s => (s (τ β)).re * n s) =
        _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog K (fun s => ((s.comp τ) β).re) + _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog K n := by
      unfold _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      exact Real.log_mul (ne_of_gt (hβ (s.comp τ)).1) (ne_of_gt (hn s))
    have hres := _root_.GlobalTheory.meanLog_comp τ (fun s : E →+* ℂ => (s β).re)
    rw [hsplit, hres, ← hsumE]
    unfold _root_.ReciprocityTheory.GeometryOfNumbersTheory.meanLog
    rfl
  have hlog𝔞' : Real.log (FractionalIdeal.absNorm 𝔞' : ℝ) =
      Real.log |((Algebra.norm ℚ β : ℚ) : ℝ)| + Real.log (FractionalIdeal.absNorm 𝔞 : ℝ) := by
    rw [h𝔞'def, map_mul, FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, Rat.cast_abs,
      Real.log_mul, _root_.GlobalTheory.log_absNorm_conjFrac h𝔞]
    · exact abs_ne_zero.mpr (Rat.cast_ne_zero.mpr ((Algebra.norm_ne_zero_iff).mpr hβ0))
    · exact Rat.cast_ne_zero.mpr (fun h0 => _root_.GlobalTheory.conjFrac_ne_zero h𝔞
        (FractionalIdeal.absNorm_eq_zero_iff.mp h0))
  have hinv : -Real.log (FractionalIdeal.absNorm 𝔟⁻¹ : ℝ) / finrank ℚ K =
      Real.log (FractionalIdeal.absNorm 𝔟 : ℝ) / finrank ℚ K := by
    rw [map_inv₀, Rat.cast_inv, Real.log_inv, neg_neg]
  rw [hdeg, hinv, h𝔟log, hlog𝔞', hM]
  ring
end _root_.GlobalTheory.CM
end GlobalTheory.CM
