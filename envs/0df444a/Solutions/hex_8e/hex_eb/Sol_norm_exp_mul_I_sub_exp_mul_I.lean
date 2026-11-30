-- Prove2me | solution 1 for norm_exp_mul_I_sub_exp_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:34:07.270881+00:00
-- url     : https://prove2.me/submissions/3d540dc2-8fc0-4b33-8705-fee19dfdf477

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory

theorem solution (a b : ℝ) :
    ‖exp (a * I) - exp (b * I)‖ = ‖exp ((b - a : ℝ) * I) - 1‖ := by
  have h : exp (a * I) - exp (b * I) = exp (a * I) * (1 - exp (((b - a : ℝ) : ℂ) * I)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev]
