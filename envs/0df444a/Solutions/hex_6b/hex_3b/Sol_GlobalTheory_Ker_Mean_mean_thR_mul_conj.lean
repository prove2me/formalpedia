-- Prove2me | solution 1 for GlobalTheory.Ker.Mean.mean_thR_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:39:46.557833+00:00
-- url     : https://prove2.me/submissions/a83907fa-22cc-4c86-9031-68ce6895ea22

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_e4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFn
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledGaussianKernelDiagonalTranslationInvarianStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConj
import Theorems.hex_48.hex_48.Thm_GlobalTheory_Ker_Mean_mean_tsum
import Theorems.hex_73.hex_9a.Thm_GlobalTheory_Ker_Mean_expo_shift
import Theorems.hex_41.hex_f2.Thm_GlobalTheory_Ker_Mean_EFR_add_right
import Theorems.hex_a0.hex_d4.Thm_GlobalTheory_Ker_Mean_EFR_smul_right
import Theorems.hex_1f.hex_31.Thm_GlobalTheory_Ker_Mean_continuous_EFR
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_Ker_Mean_exists_EFR_ne
import Theorems.hex_75.hex_09.Thm_GlobalTheory_Ker_Mean_span_latR
import Theorems.hex_cb.hex_60.Thm_GlobalTheory_Ker_Mean_exists_int_mem
import Theorems.hex_15.hex_ca.Thm_GlobalTheory_Ker_Mean_EFR_nsmul_left
import Theorems.hex_95.hex_60.Thm_GlobalTheory_SW_DblEx_dbl_spec
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_65.hex_e3.Thm_GlobalTheory_SW_thH_summable_and_inj
import Theorems.hex_b1.hex_52.Thm_GlobalTheory_T_doubledGaussianKernel_diagonal_translation_invariant
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_T_realPeriodMap_homeomorph_riemannForm_density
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
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical Pointwise
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Mean
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (X : Data E r)
  (idx : Fin g ≃ X.Ψ × Fin r) {n : ℕ}
namespace GlobalTheory.Ker.Mean
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N → ∀ Fd : Set (WR X n), IsAddFundamentalDomain (latR X n N) Fd volume → ∀ a b : WR X n, ((volume Fd).toReal : ℂ)⁻¹ * ∫ w in Fd, cexp (π * I * (EFR X w (a - b) : ℝ)) * (thR X bas idx φ₁ x₁ (w + a) * conj (thR X bas idx φ₂ x₂ (w + b))) = dbl X bas idx φ₁ φ₂ 0 * (gaussR X bas idx x₁ (zR X idx x₁ a) * conj (gaussR X bas idx x₂ (zR X idx x₂ b)) * kZero X idx x₁ x₂ (zR X idx x₁ a) (fun k i => conj (zR X idx x₂ b k i))) := by
  intro E _ _ _ r X g q0 hr bas idx n hs hn x₁ hx₁ x₂ hx₂ φ₁ φ₂ h₁ h₂
  obtain ⟨hsb, hdbl, -⟩ := GlobalTheory.SW.DblEx.dbl_spec E r X g bas idx n hs hn φ₁ φ₂ h₁ h₂
  obtain ⟨hty, hZ, hdet⟩ := GlobalTheory.SW.dblZ_mem_Hn E r X x₁ hx₁ x₂ hx₂
  obtain ⟨-, -, hEF, hdense, -⟩ := GlobalTheory.T.realPeriodMap_homeomorph_riemannForm_density E r X g q0 hr bas idx n hs hn x₁ hx₁
  have hsum := (GlobalTheory.SW.thH_summable_and_inj E X.Ψ hty n r _ hsb _ hZ).1
  obtain ⟨R, hR, hsupp, -⟩ := hsb
  obtain ⟨M, hM, hMΛ⟩ := exists_int_mem X
  refine ⟨M * R, Nat.mul_pos hM hR, ?_⟩
  rintro N hN ⟨d, rfl⟩ Fd hF a b
  set ψ := dbl X bas idx φ₁ φ₂
  set K := gaussR X bas idx x₁ (zR X idx x₁ a) * conj (gaussR X bas idx x₂ (zR X idx x₂ b)) *
    kZero X idx x₁ x₂ (zR X idx x₁ a) (fun k i => conj (zR X idx x₂ b k i)) with hK
  let c : Matrix (Fin n) (Fin r) E → ℂ := fun x => ψ x * cexp (2 * π * I * expo X.Ψ x (dblZ X x₁ x₂)
    (dblz X idx x₁ x₂ (zR X idx x₁ a) (fun k i => conj (zR X idx x₂ b k i)))
    (dblz' X idx x₁ x₂ (zR X idx x₁ a) (fun k i => conj (zR X idx x₂ b k i))))
  let χ : Matrix (Fin n) (Fin r) E → WR X n → ℂ := fun x w =>
    cexp (2 * π * I * (EFR X (embR X x) w : ℝ))
  have hint : ∀ w, cexp (π * I * (EFR X w (a - b) : ℝ)) *
      (thR X bas idx φ₁ x₁ (w + a) * conj (thR X bas idx φ₂ x₂ (w + b))) =
      K * ∑' x, c x * χ x w := by
    intro w
    have e1 := hdbl x₁ hx₁ x₂ hx₂ (zR X idx x₁ (w + a)) (fun k i => conj (zR X idx x₂ (w + b) k i))
    simp only [conj_conj] at e1
    have e2 := GlobalTheory.T.doubledGaussianKernel_diagonal_translation_invariant E r X g q0 hr bas idx n hs hn x₁ hx₁ x₂ hx₂ a b w
    have e3 : thH X.Ψ ψ (dblZ X x₁ x₂)
        (dblz X idx x₁ x₂ (zR X idx x₁ (w + a)) (fun k i => conj (zR X idx x₂ (w + b) k i)))
        (dblz' X idx x₁ x₂ (zR X idx x₁ (w + a)) (fun k i => conj (zR X idx x₂ (w + b) k i))) =
        ∑' x, c x * χ x w := by
      refine tsum_congr fun x => ?_
      rw [expo_shift X idx x₁ x₂ (fun τ => (hdet τ).1) (fun τ => (hdet τ).2.1), mul_add,
        Complex.exp_add, ← mul_assoc]
    rw [hK, ← e2, ← e3]
    simp only [thR, map_mul]
    rw [mul_mul_mul_comm (gaussR _ _ _ _ _), e1]
    ring
  simp only [hint]
  haveI : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable (Matrix (Fin n) (Fin r) E) := inferInstanceAs (Countable (Fin n → Fin r → E))
  have hadd : ∀ x v w, χ x (v + w) = χ x v * χ x w := fun x v w => by
    simp only [χ]
    rw [EFR_add_right, ← Complex.exp_add]; congr 1; push_cast; ring
  have hzero : ∀ x, χ x 0 = 1 := fun x => by
    have := EFR_smul_right X 0 (embR X x) 0
    simp only [zero_smul, zero_mul] at this
    simp [χ, this]
  haveI : (volume : Measure (Fin r → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (volume : Measure (Fin n → Fin r → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (volume : Measure (WR X n)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have key := mean_tsum (μ := volume) (latR X n (M * R * d)) (span_latR X hdense hN) hF c (hsum _ _) χ
    (fun x => by
      have := continuous_EFR X (embR X x)
      simp only [χ]
      fun_prop)
    (fun x v => by
      simp only [χ]
      rw [show 2 * π * I * ((EFR X (embR X x) v : ℝ) : ℂ) =
        ((2 * π * EFR X (embR X x) v : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I])
    hadd ?_ 0 (fun v => by
      have := EFR_nsmul_left X 0 (embR X 0) v
      rw [← embR_nsmul] at this
      simp only [smul_zero, Nat.cast_zero, zero_mul] at this
      simp [χ, this]) ?_
  · rw [integral_const_mul, mul_left_comm, key, mul_comm]
    congr 1
    simp [c, expo, dotProduct]
  · intro x hx l hl
    have hx' := hsupp x (left_ne_zero_of_mul hx)
    induction hl using AddSubgroup.closure_induction with
    | mem l hl =>
      obtain ⟨y, hy, rfl⟩ := hl
      have hm : ∀ k, (((M * R : ℕ) : E) • x) k ∈ X.Λ := fun k => by
        have := hMΛ (((R : E) • x) k) (hx' k)
        rw [Nat.cast_mul, mul_smul]
        exact this
      have hi : ∀ k, ∃ m : ℤ, EF X ((((M * R : ℕ) : E) • x) k) (y k) = m := fun k => by
        have := hs (bas.symm ⟨_, hm k⟩) (bas.symm ⟨_, hy k⟩)
        simp only [LinearEquiv.apply_symm_apply] at this
        exact ⟨_, this.trans (Int.cast_neg _).symm⟩
      choose m hm' using hi
      have e := hEF (((M * R : ℕ) : E) • x) y
      simp only [hm'] at e
      rw [embR_nsmul, EFR_nsmul_left] at e
      have e' : EFR X (embR X x) ((M * R * d) • embR X y) = ((d * ∑ k, m k : ℤ) : ℝ) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, EFR_smul_right, Nat.cast_mul, mul_comm _ (d : ℝ), mul_assoc, e]
        push_cast; rfl
      simp only [χ]
      rw [e', ← Complex.exp_int_mul_two_pi_mul_I (d * ∑ k, m k)]
      congr 1
      rw [ofReal_intCast]; ring
    | zero => exact hzero x
    | add l l' _ _ h h' => rw [hadd, h, h', one_mul]
    | neg l _ h =>
      have := hadd x l (-l)
      rw [add_neg_cancel, hzero, h, one_mul] at this
      exact this.symm
  · intro x hx
    obtain ⟨w, hw⟩ := exists_EFR_ne X x hx
    refine ⟨(2 * EFR X (embR X x) w)⁻¹ • w, ?_⟩
    simp only [χ]
    rw [EFR_smul_right, show (2 * EFR X (embR X x) w)⁻¹ * EFR X (embR X x) w = 1 / 2 by field_simp,
      show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
    norm_num
end GlobalTheory.Ker.Mean
