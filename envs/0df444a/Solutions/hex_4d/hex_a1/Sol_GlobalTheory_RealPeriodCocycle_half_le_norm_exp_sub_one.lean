-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.half_le_norm_exp_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:44.936798+00:00
-- url     : https://prove2.me/submissions/cd2b35e0-fa79-4140-ad21-a8cf41c73544

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution (n : ℕ) {w : ℂ} (hw : ‖w‖ = (2 * n + 1) * π) :
    1 / 2 ≤ ‖Complex.exp w - 1‖ := by
  have hπ : 3 < π := Real.pi_gt_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hne : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
  by_cases h1 : 1 ≤ w.re
  · have h2 := norm_sub_norm_le (Complex.exp w) 1
    have h3 := Real.add_one_le_exp w.re
    rw [hne, norm_one] at h2
    linarith
  by_cases h2 : w.re ≤ -1
  · have h3 := norm_sub_norm_le 1 (Complex.exp w)
    rw [hne, norm_one, norm_sub_rev] at h3
    have h4 : Real.exp w.re ≤ Real.exp (-1) := Real.exp_le_exp.2 h2
    have h5 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_neg_one_lt_d9
      linarith
    linarith
  push Not at h1 h2
  set ρ : ℝ := (2 * n + 1) * π with hρ
  have hρ1 : 1 ≤ ρ := by nlinarith
  have hsq : w.re ^ 2 + w.im ^ 2 = ρ ^ 2 := by
    rw [← hw, Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : w.re ^ 2 ≤ 1 := by nlinarith
  have hup : |w.im| ≤ ρ := hw ▸ Complex.abs_im_le_norm w
  have hlo : ρ - 1 ≤ |w.im| := by
    apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
    rw [sq_abs]
    nlinarith
  have hcos : Real.cos w.im ≤ 0 := by
    have e : Real.cos w.im = - Real.cos (ρ - |w.im|) := by
      rw [← Real.cos_abs w.im]
      have : |w.im| = (π - (ρ - |w.im|)) + n * (2 * π) := by rw [hρ]; ring
      conv_lhs => rw [this]
      rw [Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
    rw [e, neg_nonpos]
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith
  have h3 := Complex.abs_re_le_norm (Complex.exp w - 1)
  rw [Complex.sub_re, Complex.exp_re, Complex.one_re] at h3
  have h4 : Real.exp w.re * Real.cos w.im ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos
  have h5 := neg_abs_le (Real.exp w.re * Real.cos w.im - 1)
  have h6 := neg_le_abs (Real.exp w.re * Real.cos w.im - 1)
  linarith
end GlobalTheory.RealPeriodCocycle
