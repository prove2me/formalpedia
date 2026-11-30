-- Prove2me | solution 1 for integral_fderiv_fderiv_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:57.172748+00:00
-- url     : https://prove2.me/submissions/501f671c-8e50-455a-a433-f862f1156c62

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_39.hex_83.Thm_fderiv_fderiv_apply_eq
public import Theorems.hex_f5.hex_15.Thm_hasCompactSupport_clm_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {w ψ : ℂ → ℂ} (hw : ContDiff ℝ 2 w) (hψ : ContDiff ℝ 2 ψ)
    (hwc : HasCompactSupport w) (v : ℂ) :
    ∫ x, fderiv ℝ (fderiv ℝ w) x v v * ψ x = ∫ x, w x * fderiv ℝ (fderiv ℝ ψ) x v v := by
  set g : ℂ → ℂ := fun y => fderiv ℝ w y v
  set h : ℂ → ℂ := fun y => fderiv ℝ ψ y v
  have hw1 : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hg : ContDiff ℝ 1 g := hw1.clm_apply contDiff_const
  have hh : ContDiff ℝ 1 h := hψ1.clm_apply contDiff_const
  have hgc : HasCompactSupport g := hasCompactSupport_clm_apply (hwc.fderiv (𝕜 := ℝ)) v
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hhd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hdg : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdh : Continuous fun x => fderiv ℝ h x v :=
    (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgcont : Continuous g := hg.continuous
  have hhcont : Continuous h := hh.continuous
  have hdgc : HasCompactSupport fun x => fderiv ℝ g x v :=
    hasCompactSupport_clm_apply (hgc.fderiv (𝕜 := ℝ)) v
  -- first integration by parts: `∫ ψ ∂g = -∫ ∂ψ g`
  have e1 : ∫ x, ψ x * fderiv ℝ g x v = -∫ x, fderiv ℝ ψ x v * g x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hhcont.mul hgcont).integrable_of_hasCompactSupport hgc.mul_left)
      ((hψ.continuous.mul hdg).integrable_of_hasCompactSupport hdgc.mul_left)
      ((hψ.continuous.mul hgcont).integrable_of_hasCompactSupport hgc.mul_left) (fun x _ => hψd x) (fun x _ => hgd x)
  -- second integration by parts: `∫ w ∂h = -∫ ∂w h`
  have e2 : ∫ x, w x * fderiv ℝ h x v = -∫ x, fderiv ℝ w x v * h x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hgcont.mul hhcont).integrable_of_hasCompactSupport hgc.mul_right)
      ((hw.continuous.mul hdh).integrable_of_hasCompactSupport hwc.mul_right)
      ((hw.continuous.mul hhcont).integrable_of_hasCompactSupport hwc.mul_right) (fun x _ => hwd x) (fun x _ => hhd x)
  have l1 : ∀ x, fderiv ℝ (fderiv ℝ w) x v v * ψ x = ψ x * fderiv ℝ g x v := fun x => by
    rw [fderiv_fderiv_apply_eq hw, mul_comm]
  have l2 : ∀ x, w x * fderiv ℝ (fderiv ℝ ψ) x v v = w x * fderiv ℝ h x v := fun x => by
    rw [fderiv_fderiv_apply_eq hψ]
  simp_rw [l1, l2, e1, e2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [g, h]; ring
