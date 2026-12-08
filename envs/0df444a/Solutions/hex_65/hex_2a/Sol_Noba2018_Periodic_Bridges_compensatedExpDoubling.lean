-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.compensatedExpDoubling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:17:38.953688+00:00
-- url     : https://prove2.me/submissions/da19c1d9-e905-4962-914d-c8a5fd36afbd

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Set
noncomputable section
set_option autoImplicit false

theorem solution (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-(2*x))-1+2*x ≤ 4*(Real.exp (-x)-1+x) := by
  let f := fun t : ℝ => 4*Real.exp (-t)-Real.exp (-(2*t))-3+2*t
  have hd (t : ℝ) :
      HasDerivAt f (2*(1-Real.exp (-t))^2) t := by
    have e1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
      simpa [id,Pi.neg_apply] using ((hasDerivAt_id t).neg.exp)
    have e2 : HasDerivAt (fun y : ℝ => Real.exp (-(2*y))) (-2*Real.exp (-(2*t))) t := by
      simpa [id,Pi.neg_apply,mul_comm,neg_mul,mul_neg] using
        (((hasDerivAt_id t).const_mul (2 : ℝ)).neg.exp)
    have he : Real.exp (-(2*t)) = (Real.exp (-t))^2 := by
      rw [show -(2*t) = -t + -t by ring,Real.exp_add,pow_two]
    have H := (((e1.const_mul 4).sub e2).sub_const 3).add ((hasDerivAt_id t).const_mul 2)
    have hh : 4*(-Real.exp (-t))-(-2*Real.exp (-(2*t)))+2*1 =
        2*(1-Real.exp (-t))^2 := by rw [he]; ring
    change HasDerivAt f (4*(-Real.exp (-t))-(-2*Real.exp (-(2*t)))+2*1) t at H
    exact hh ▸ H
  have hm : MonotoneOn f (Ici (0 : ℝ)) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ => by rw [(hd t).deriv]; positivity)
  have he := hm (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr hx) hx
  have hz : f 0 = 0 := by simp [f]; norm_num
  rw [hz] at he
  dsimp [f] at he
  linarith
