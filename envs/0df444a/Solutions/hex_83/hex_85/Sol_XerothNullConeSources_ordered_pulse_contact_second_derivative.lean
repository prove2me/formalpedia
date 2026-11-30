-- Prove2me | solution 1 for XerothNullConeSources.ordered_pulse_contact_second_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:53:44.817567+00:00
-- url     : https://prove2.me/submissions/6712f875-8c51-489f-9cf3-c643d0bf4d33

import Mathlib

open NormedSpace

theorem solution {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (A B C : E) :
    deriv (deriv (fun j : ℝ =>
      (exp (j • B) * exp ((j^2 / 2) • C)) * exp (j • A))) 0 =
      C + B*B + (B*A + B*A) + A*A := by
  let f : ℝ → E := fun j => exp (j • B)
  let g : ℝ → E := fun j => exp ((j^2 / 2) • C)
  let h : ℝ → E := fun j => exp (j • A)
  have hf (j : ℝ) : HasDerivAt f (f j * B) j := hasDerivAt_exp_smul_const B j
  have hh (j : ℝ) : HasDerivAt h (h j * A) j := hasDerivAt_exp_smul_const A j
  have hg (j : ℝ) : HasDerivAt g (j • (g j * C)) j := by
    have hs : HasDerivAt (fun j : ℝ => j^2/2) j j := by
      have d : HasDerivAt (fun x : ℝ => (x*x)/2) ((1*j+j*1)/2) j :=
        ((hasDerivAt_id j).mul (hasDerivAt_id j)).div_const 2
      have value : (1*j+j*1)/2 = j := by ring
      simpa only [pow_two, value] using d
    exact (hasDerivAt_exp_smul_const C (j^2/2)).scomp j hs
  have df : deriv (fun j : ℝ => f j * g j * h j) = fun j =>
      (f j * B * g j + f j * (j • (g j * C))) * h j +
      (f j * g j) * (h j * A) := by
    funext j
    exact (((hf j).mul (hg j)).mul (hh j)).deriv
  change deriv (deriv (fun j : ℝ => f j * g j * h j)) 0 = _
  rw [df]
  have f0 : f 0 = 1 := by simp [f]
  have g0 : g 0 = 1 := by simp [g]
  have h0 : h 0 = 1 := by simp [h]
  have derivContact := (hasDerivAt_id (0 : ℝ)).smul ((hg 0).mul_const C)
  have derivLeft := ((((hf 0).mul_const B).mul (hg 0)).add ((hf 0).mul derivContact)).mul (hh 0)
  have derivRight := ((hf 0).mul (hg 0)).mul ((hh 0).mul_const A)
  convert (derivLeft.add derivRight).deriv using 1 <;>
    simp [Pi.add_apply, Pi.mul_apply, f0, g0, h0] <;> abel
