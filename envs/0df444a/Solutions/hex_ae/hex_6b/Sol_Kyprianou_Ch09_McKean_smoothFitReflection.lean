-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.smoothFitReflection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:20:00.392488+00:00
-- url     : https://prove2.me/submissions/6692376f-e877-43ee-8223-1f81a584c37b

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.Group.Pointwise.Interval

open Set Kyprianou.Ch09.B1
open scoped Pointwise
set_option autoImplicit false

/-- Smooth fit, including both one-sided derivatives, is preserved by
reflection about zero, which exchanges the left and right sides. -/
theorem solution (v : ℝ → ℝ) (x : ℝ) :
    SmoothFitAt (fun y => v (-y)) x ↔ SmoothFitAt v (-x) := by
  have hLeft (f : ℝ → ℝ) (a : ℝ) (h : DifferentiableWithinAt ℝ f (Ici (-a)) (-a)) :
      DifferentiableWithinAt ℝ (fun y => f (-y)) (Iic a) a := by
    exact h.comp a ((differentiableAt_id.neg).differentiableWithinAt)
      (fun y hy => mem_Ici.mpr (neg_le_neg (mem_Iic.mp hy)))
  have hRight (f : ℝ → ℝ) (a : ℝ) (h : DifferentiableWithinAt ℝ f (Iic (-a)) (-a)) :
      DifferentiableWithinAt ℝ (fun y => f (-y)) (Ici a) a := by
    exact h.comp a ((differentiableAt_id.neg).differentiableWithinAt)
      (fun y hy => mem_Iic.mpr (neg_le_neg (mem_Ici.mp hy)))
  unfold SmoothFitAt
  have hLeftDeriv := derivWithin_comp_neg v (Iic x) x
  have hRightDeriv := derivWithin_comp_neg v (Ici x) x
  have hIic : -(Iic x) = Ici (-x) := by ext y; simp
  have hIci : -(Ici x) = Iic (-x) := by ext y; simp
  rw [hIic] at hLeftDeriv
  rw [hIci] at hRightDeriv
  rw [hLeftDeriv,hRightDeriv]
  constructor
  · rintro ⟨hL,hR,hE⟩
    have hL' : DifferentiableWithinAt ℝ (fun y => v (-y)) (Iic (- -x)) (- -x) := by simpa only [neg_neg] using hL
    have hR' : DifferentiableWithinAt ℝ (fun y => v (-y)) (Ici (- -x)) (- -x) := by simpa only [neg_neg] using hR
    refine ⟨?_,?_,(neg_injective hE).symm⟩
    · simpa only [neg_neg] using hLeft _ (-x) hR'
    · simpa only [neg_neg] using hRight _ (-x) hL'
  · rintro ⟨hL,hR,hE⟩
    exact ⟨hLeft v x hR,hRight v x hL,congrArg Neg.neg hE.symm⟩
