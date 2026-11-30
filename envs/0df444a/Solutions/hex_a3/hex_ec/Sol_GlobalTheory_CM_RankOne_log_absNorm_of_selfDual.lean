-- Prove2me | solution 1 for GlobalTheory.CM.RankOne.log_absNorm_of_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:59:07.967616+00:00
-- url     : https://prove2.me/submissions/b248f953-85f5-449e-8860-cf97b6030ffb

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinrankEqOfInjectiveOfSpan
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_78.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealTraceFormRankOne
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_db.hex_84.Thm_GlobalTheory_conjFrac_ne_zero
import Theorems.hex_bc.hex_dc.Thm_GlobalTheory_log_absNorm_conjFrac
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
theorem _root_.solution {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (h𝔞 : 𝔞 ≠ 0) {c : E} (hc : c ≠ 0)
    (h : ∀ v, v ∈ 𝔞 ↔ ∀ y ∈ 𝔞, ∃ n : ℤ, Algebra.trace ℚ E (c * v * IsCMField.complexConj E y) = n) :
    2 * Real.log (FractionalIdeal.absNorm 𝔞 : ℚ) + Real.log |(Algebra.norm ℚ c : ℚ)| =
      -(Module.finrank ℚ E * Real.log (rootDiscr E)) := by
  have h0 := conjFrac_ne_zero h𝔞
  have h1 : FractionalIdeal.dual ℤ ℚ (conjFrac 𝔞) = FractionalIdeal.spanSingleton _ c * 𝔞 := by
    ext w
    obtain ⟨v, rfl⟩ : ∃ v, w = c * v := ⟨c⁻¹ * w, (mul_inv_cancel_left₀ hc w).symm⟩
    have : c * v ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) c * 𝔞 ↔ v ∈ 𝔞 := by
      rw [FractionalIdeal.mem_singleton_mul]
      exact ⟨fun ⟨y, hy, e⟩ => mul_left_cancel₀ hc e ▸ hy, fun hv => ⟨v, hv, rfl⟩⟩
    rw [this, h, FractionalIdeal.mem_dual h0]
    constructor
    · intro hh y hy
      obtain ⟨n, hn⟩ := hh _ (cc_mem_conjFrac.2 hy)
      exact ⟨n, hn.symm⟩
    · intro hh y hy
      obtain ⟨n, hn⟩ := hh _ (mem_conjFrac.1 hy)
      refine ⟨n, ?_⟩
      rw [FD.cc, IsCMField.complexConj_apply_apply] at hn
      exact hn.symm
  rw [FractionalIdeal.dual_eq_mul_inv, ← inv_inv (FractionalIdeal.dual ℤ ℚ 1),
    ← coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)] at h1
  have nz : ∀ {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E}, 𝔞 ≠ 0 → (FractionalIdeal.absNorm 𝔞 : ℝ) ≠ 0 :=
    fun h => by simpa using h
  have h3 := congrArg (fun 𝔞 => Real.log (FractionalIdeal.absNorm 𝔞 : ℚ)) h1
  have hN : (Algebra.norm ℚ c : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 hc
  have hd : (0 : ℝ) < (|discr E| : ℤ) := by exact_mod_cast abs_pos.2 (discr_ne_zero E)
  have h2 : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  simp only [map_mul, map_inv₀, Rat.cast_mul, Rat.cast_inv, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.absNorm_span_singleton, absNorm_differentIdeal E (𝓞 E), Rat.cast_natCast, Nat.cast_natAbs,
    Rat.cast_intCast] at h3
  rw [Real.log_mul (inv_ne_zero hd.ne') (inv_ne_zero (nz h0)), Real.log_inv, Real.log_inv,
    log_absNorm_conjFrac h𝔞, Real.log_mul (by simpa using hN) (nz h𝔞)] at h3
  rw [rootDiscr_def, Real.log_rpow hd, mul_inv_cancel_left₀ h2.ne', ← Rat.cast_abs]
  linarith
end GlobalTheory.CM.RankOne
