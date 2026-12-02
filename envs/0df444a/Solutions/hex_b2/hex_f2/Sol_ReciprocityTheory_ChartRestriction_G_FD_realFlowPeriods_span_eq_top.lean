-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.realFlowPeriods_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:35:47.683704+00:00
-- url     : https://prove2.me/submissions/5fe6285c-e9ac-40f6-9320-910920a5faf3

import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_34.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegerApproximationCountHolds
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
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
import Theorems.hex_1f.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralTraceNormBounds_cc_cc
import Theorems.hex_98.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_emb_cc
import Theorems.hex_16.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_integerApproximationCount_holds
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex Module
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.FD
theorem _root_.solution {r : ℕ} (X : Data E r) (la : Wt X.Ψ r) :
    Submodule.span ℝ {p : X.Ψ → ℝ | ∃ a : E, cc a = a ∧ IsIntegral ℤ a ∧
      p = fun τ => ((X.m * X.chiOrd la : ℕ) : ℝ) * (τ.1 a).re} = ⊤ := by
  classical
  have hNpos : (0 : ℝ) < ((X.m * X.chiOrd la : ℕ) : ℝ) := by
    have h1 : 0 < X.m := X.m_pos
    have h2 : 0 < X.chiOrd la := (X.χ_fin la).choose_spec.1
    exact_mod_cast Nat.mul_pos h1 h2
  have hD := integerApproximationCount_holds (E := E)
  unfold IntegerApproximationCount at hD
  obtain ⟨happrox, -⟩ := hD r X
  have hadd : ∀ x y : E, cc (x + y) = cc x + cc y := by
    intro x y
    unfold cc
    exact map_add _ x y
  rw [eq_top_iff]
  intro v _
  rw [← SetLike.mem_coe]
  apply (Submodule.closed_of_finiteDimensional _).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  set N : ℝ := ((X.m * X.chiOrd la : ℕ) : ℝ) with hN
  set B : ℝ := 2 * (fdeg E : ℝ) ^ 2 * rdE E with hB
  set t : ℝ := (|B| + 1) / ε with ht
  have htpos : 0 < t := div_pos (by positivity) hε
  have hεt : ε * t = |B| + 1 := by
    rw [ht]
    field_simp
  obtain ⟨α, hα⟩ := happrox (fun τ => ((t * v τ : ℝ) : ℂ))
  set a : E := (α : E) + cc (α : E) with ha
  have hcca : cc a = a := by
    rw [ha, hadd, cc_cc, add_comm]
  have hinta : IsIntegral ℤ a := by
    have h0 : IsIntegral ℤ (α : E) := NumberField.RingOfIntegers.isIntegral_coe α
    exact h0.add (isIntegral_cc h0)
  have hre : ∀ τ : X.Ψ, (τ.1 a).re = 2 * (τ.1 (α : E)).re := by
    intro τ
    rw [ha, map_add, emb_cc, Complex.add_re, Complex.conj_re]
    ring
  refine ⟨(1 / (2 * N * t)) • (fun τ : X.Ψ => N * (τ.1 a).re), ?_, ?_⟩
  · rw [SetLike.mem_coe]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨a, hcca, hinta, rfl⟩
  · rw [dist_eq_norm]
    have hlt : ∀ τ : X.Ψ,
        ‖(v - (1 / (2 * N * t)) • (fun τ : X.Ψ => N * (τ.1 a).re)) τ‖ < ε := by
      intro τ
      have hval : (v - (1 / (2 * N * t)) • (fun τ : X.Ψ => N * (τ.1 a).re)) τ
          = (t * v τ - (τ.1 (α : E)).re) / t := by
        have hN0 : N ≠ 0 := hNpos.ne'
        have ht0 : t ≠ 0 := htpos.ne'
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hre]
        field_simp <;> ring
      rw [hval, Real.norm_eq_abs, abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
      have h1 : |t * v τ - (τ.1 (α : E)).re| ≤ ‖τ.1 (α : E) - ((t * v τ : ℝ) : ℂ)‖ := by
        have h := Complex.abs_re_le_norm (τ.1 (α : E) - ((t * v τ : ℝ) : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re] at h
        rw [abs_sub_comm]
        exact h
      have h2 : ‖τ.1 (α : E) - ((t * v τ : ℝ) : ℂ)‖ ≤ B := hα τ
      linarith [le_abs_self B]
    exact (pi_norm_lt_iff hε).2 hlt
end ReciprocityTheory.ChartRestriction.G.FD
