-- Prove2me | solution 1 for GlobalTheory.deriv_deriv_comp_exp_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:40:57.655643+00:00
-- url     : https://prove2.me/submissions/79cb3756-b4b2-4bbd-b134-c73f1f3faf80

import Mathlib
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_5f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotient
import Theorems.hex_a3.hex_5a.Thm_GlobalTheory_re_leviForm_apply_smul_self
import Theorems.hex_3b.hex_3d.Thm_GlobalTheory_del_mul_dbar_re_one
import Theorems.hex_c1.hex_da.Thm_GlobalTheory_leviForm_comp_holo
import Theorems.hex_14.hex_af.Thm_GlobalTheory_leviForm_re_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open Complex Filter Topology ComplexConjugate
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (g : ℝ → ℝ) (δ c : ℝ) (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 2 g (Set.Ioo 0 δ))
    (hL : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < δ → -c ≤ (GlobalTheory.leviForm (fun z : ℂ => g ‖z‖) w 1 1).re)
    (s : ℝ) (hs : s < Real.log δ) :
    -(4 * c * Real.exp s ^ 2) ≤ deriv (deriv (fun r => g (Real.exp r))) s := by
  have hes : Real.exp s < δ := by
    rw [← Real.exp_log hδ]; exact Real.exp_lt_exp.mpr hs
  have hep := Real.exp_pos s
  have hgA : ContDiffAt ℝ 2 g (Real.exp s) := hg.contDiffAt (isOpen_Ioo.mem_nhds ⟨hep, hes⟩)
  set ζ : ℂ := (s : ℂ)
  have hnorm : ‖Complex.exp ζ‖ = Real.exp s := by simp [ζ, Complex.norm_exp]
  have hu : ContDiffAt ℝ 2 (fun z : ℂ => g ‖z‖) (Complex.exp ζ) := by
    have hne : Complex.exp ζ ≠ 0 := Complex.exp_ne_zero _
    have : ContDiffAt ℝ 2 g ‖Complex.exp ζ‖ := by rw [hnorm]; exact hgA
    exact this.comp _ (contDiffAt_norm ℝ hne)
  have hφ : ContDiffAt ℂ 2 Complex.exp ζ := Complex.contDiff_exp.contDiffAt
  have L1 := leviForm_comp_holo hu hφ 1 1
  have hfd : fderiv ℂ Complex.exp ζ 1 = Complex.exp ζ := by
    rw [(Complex.hasDerivAt_exp _).hasFDerivAt.fderiv]; simp
  rw [hfd] at L1
  have hfun : (fun x : ℂ => g ‖Complex.exp x‖) = fun x : ℂ => (fun r => g (Real.exp r)) x.re := by
    funext x; simp [Complex.norm_exp]
  rw [hfun] at L1
  have hk : ContDiffAt ℝ 2 (fun r => g (Real.exp r)) ((fun x : ℂ => x.re) ζ) := by
    show ContDiffAt ℝ 2 (fun r => g (Real.exp r)) s
    exact hgA.comp s Real.contDiff_exp.contDiffAt
  have hre : ContDiffAt ℝ 2 (fun x : ℂ => x.re) ζ := reCLM.contDiff.contDiffAt
  have L2 := leviForm_real_comp hk hre 1 1
  rw [leviForm_re_eq_zero (f := fun x : ℂ => x) contDiffAt_id, del_mul_dbar_re_one] at L2
  have hζre : ζ.re = s := by simp [ζ]
  rw [hζre, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, mul_zero, zero_add] at L2
  have key := congrArg Complex.re (L1.symm.trans L2)
  rw [re_leviForm_apply_smul_self] at key
  simp at key
  have hL' := hL (Complex.exp ζ) (by rw [hnorm]; exact hep) (by rw [hnorm]; exact hes)
  have hns : Complex.normSq (Complex.exp ζ) = Real.exp s ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]
  rw [hns] at key
  nlinarith [sq_nonneg (Real.exp s), mul_le_mul_of_nonneg_left hL' (sq_nonneg (Real.exp s))]
end GlobalTheory
