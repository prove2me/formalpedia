-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.B_zero_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:04:24.728544+00:00
-- url     : https://prove2.me/submissions/76489785-54b5-4464-a086-41defedb829e

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k : ℕ) : B 0 (k + 1) = (k + 1) * B 0 k - 1 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => (1 - t) ^ (k + 1) * exp t)
      (t ^ 0 * (1 - t) ^ (k + 1) * exp t - (k + 1) * (t ^ 0 * (1 - t) ^ k * exp t)) t := by
    intro t _
    have h1 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow (k + 1)
    refine (h1.mul (hasDerivAt_exp t)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at hint
  unfold B
  simp only [pow_zero, one_mul] at hint ⊢
  norm_num at hint
  linarith
end SumsDifferences.GridClosedForm
