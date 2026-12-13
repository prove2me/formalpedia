-- Prove2me | solution 1 for KLP2012.Bridges.controlledStepRemainder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:29:59.756299+00:00
-- url     : https://prove2.me/submissions/7dc824e9-6a02-445f-94d6-ed3346ff9b31

import Mathlib
open Set
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (M L : ℝ) (hM : ∀ z, ‖deriv f z‖≤M)
    (hL : ∀ y z : ℝ, ‖deriv f y-deriv f z‖≤L*‖y-z‖)
    (hL0 : 0≤L) (x j d : ℝ) (hd : 0≤d) :
    ‖f (x+j-d)-f (x+j)+d*deriv f x‖≤d*min (2*M) (L*(‖j‖+d)) := by
  let g (s : ℝ) := f (x+j-s)-f (x+j)+s*deriv f x
  let g' (s : ℝ) := -deriv f (x+j-s)+deriv f x
  have hDeriv (s : ℝ) : HasDerivAt g (g' s) s := by
    have ht : HasDerivAt (fun z : ℝ=>x+j-z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (x+j)
    have h := (((hf (x+j-s)).hasDerivAt.comp s ht).sub_const (f (x+j))).add
      ((hasDerivAt_id s).mul_const (deriv f x))
    have hg : g = (fun z=>f (x+j-z)-f (x+j))+(fun z=>z*deriv f x) := rfl
    rw [hg]
    simpa only [g',Function.comp_def,id_eq,mul_neg,mul_one,one_mul] using h
  have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) d) : ‖g' s‖ ≤ (min (2*M) (L*(‖j‖+d)) : ℝ) := by
    have hs0 : (0:ℝ) ≤ s := hs.1
    have hLe : ‖(x+j-s)-x‖≤‖j‖+d := by
      rw [show x+j-s-x=j-s by ring]
      exact (norm_sub_le _ _).trans (by simp [Real.norm_eq_abs,abs_of_nonneg hs0,hs.2.le])
    rw [le_min_iff]
    constructor
    · dsimp only [g']
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hM (x+j-s),hM x])
    · have h := hL (x+j-s) x
      have he : g' s = -(deriv f (x+j-s)-deriv f x) := by dsimp [g']; ring
      rw [he,norm_neg]
      exact h.trans (mul_le_mul_of_nonneg_left hLe hL0)
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s∈Icc (0:ℝ) d)=>(hDeriv s).hasDerivWithinAt) hb d ⟨hd,le_rfl⟩
  simpa only [g,sub_zero,sub_self,zero_mul,mul_zero,add_zero,mul_comm] using H
