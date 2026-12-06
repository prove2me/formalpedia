-- Prove2me | solution 1 for Kyprianou.Ch09.strictJumpLaplaceLossDoubleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:42:59.830968+00:00
-- url     : https://prove2.me/submissions/8da4f985-29ec-4edc-93e3-0e568c667467

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem solution (J : Measure ℝ)
    (h : 0 < ∫ y in Ioi (0 : ℝ), 1 - Real.exp (-y) ∂J) :
    (∫ y in Ioi (0 : ℝ), 1 - Real.exp (-(2 * y)) ∂J) <
      2 * (∫ y in Ioi (0 : ℝ), 1 - Real.exp (-y) ∂J) := by
  let ν := J.restrict (Ioi (0 : ℝ))
  let f := fun y : ℝ => 1 - Real.exp (-y)
  let g := fun y : ℝ => 1 - Real.exp (-(2 * y))
  let k := fun y : ℝ => f y ^ 2
  have hi : Integrable f ν := Integrable.of_integral_ne_zero h.ne'
  have he : ∀ y : ℝ, g y = 2 * f y - k y := by
    intro y
    have hh : -(2 * y) = -y + -y := by ring
    dsimp [f,g,k]
    rw [hh,Real.exp_add]
    ring
  have hk : Integrable k ν := by
    refine hi.mono' (by fun_prop) ?_
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ (fun y hy => by
      have he1 : Real.exp (-y) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (neg_nonpos.mpr hy.le)
      have hf0 : 0 ≤ f y := sub_nonneg.mpr he1
      have hf1 : f y ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [k, pow_two, Real.norm_eq_abs, abs_of_nonneg hf0] using
        (mul_le_of_le_one_right hf0 hf1 : f y * f y ≤ f y))
  have hkpos : 0 < ∫ y, k y ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _)) hk).2
    have hs : Function.support k = Function.support f := by
      ext y
      simp [k,Function.mem_support]
    rw [hs]
    apply (integral_pos_iff_support_of_nonneg_ae ?_ hi).1 h
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ (fun y hy => sub_nonneg.mpr
      (Real.exp_zero ▸ Real.exp_le_exp.mpr (neg_nonpos.mpr hy.le)))
  change (∫ y, g y ∂ν) < 2 * ∫ y, f y ∂ν
  simp_rw [he, integral_sub (hi.const_mul _) hk, integral_const_mul]
  linarith
