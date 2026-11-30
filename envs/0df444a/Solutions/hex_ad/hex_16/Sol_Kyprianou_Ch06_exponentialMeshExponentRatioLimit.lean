-- Prove2me | solution 1 for Kyprianou.Ch06.exponentialMeshExponentRatioLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:11:56.204576+00:00
-- url     : https://prove2.me/submissions/01d7cde0-2bad-44e1-9a3a-478b0a811e96

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Filter Set
open scoped Topology
set_option autoImplicit false

/-- The discrete mesh killing-to-Laplace ratio converges to the exponent ratio. -/
theorem solution (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun h : ℝ => (1 - Real.exp (-h*a))/(1 - Real.exp (-h*b)))
      (nhdsWithin 0 (Ioi 0)) (nhds (a/b)) := by
  have hs (c : ℝ) : Tendsto (fun h : ℝ => (1-Real.exp (-h*c))/h)
      (nhdsWithin 0 (Ioi 0)) (nhds c) := by
    have hd : HasDerivAt (fun h : ℝ => 1-Real.exp (-h*c)) c 0 := by
      have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
        (((hasDerivAt_id (0:ℝ)).neg.mul_const c).exp)
      have hD : HasDerivAt (fun h : ℝ => 1-Real.exp (-h*c)) (0-Real.exp (-(0:ℝ)*c)*(-1*c)) 0 := hd
      simpa using hD
    refine hd.tendsto_slope_zero_right.congr ?_
    intro h
    simp only [zero_add,neg_zero,zero_mul,Real.exp_zero,sub_self,sub_zero,smul_eq_mul,div_eq_mul_inv]
    ring
  refine ((hs a).div (hs b) hb.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hd : 1-Real.exp (-h*b) ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh') hb))
  change ((1-Real.exp (-h*a))/h)/((1-Real.exp (-h*b))/h) = _
  field_simp
