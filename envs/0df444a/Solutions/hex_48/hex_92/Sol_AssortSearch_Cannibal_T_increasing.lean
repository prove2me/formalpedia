-- Prove2me | solution 1 for AssortSearch.Cannibal.T_increasing
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:50:20.179054+00:00
-- url     : https://prove2.me/submissions/2ea8e006-4661-4f95-97f8-a0948db424ee

import Definitions.hex_cf.hex_15.Def_AssortSearch_Cannibal_Model
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

set_option autoImplicit false

open AssortSearch.Cannibal

theorem solution (lam : ℝ) (hlam : 0 < lam) :
    (∀ x : ℝ, 0 < x →
      HasDerivAt (T lam) (1 - (1 + lam / x) * Real.exp (-lam / x)) x) ∧
    StrictMonoOn (T lam) (Set.Ioi 0) := by
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt (T lam) (1 - (1 + lam / x) * Real.exp (-lam / x)) x := by
    have hdiv : HasDerivAt (fun y : ℝ => -lam / y) (lam / x ^ 2) x := by
      convert! (hasDerivAt_const x (-lam)).fun_div (hasDerivAt_id x) (ne_of_gt hx) using 1 <;> simp
    apply ((hasDerivAt_id x).mul (hdiv.exp.const_sub 1)).congr_deriv
    simp only [id_eq, one_mul]
    field_simp [ne_of_gt hx]
    <;> ring
  refine ⟨hderiv, strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_⟩
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxpos : 0 < x := (interior_subset hx : x ∈ Set.Ioi (0 : ℝ))
    rw [(hderiv x hxpos).deriv]
    have hratio : 0 < lam / x := div_pos hlam hxpos
    have hlt := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (ne_of_gt hratio))
      (Real.exp_pos (-lam / x))
    have heq : Real.exp (lam / x) * Real.exp (-lam / x) = 1 := by
      rw [← Real.exp_add]
      have hz : lam / x + -lam / x = 0 := by ring
      rw [hz, Real.exp_zero]
    rw [heq] at hlt
    nlinarith
