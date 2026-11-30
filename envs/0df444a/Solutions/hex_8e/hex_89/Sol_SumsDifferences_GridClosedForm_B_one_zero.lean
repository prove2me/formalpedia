-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.B_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:08.146813+00:00
-- url     : https://prove2.me/submissions/7722c943-566a-4bea-9c91-2a19872aeffa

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
theorem _root_.solution : B 1 0 = 1 := by
  unfold B
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t => (t - 1) * exp t) (t ^ 1 * (1 - t) ^ 0 * exp t) t := by
    intro t _
    refine (((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_exp t)).congr_deriv ?_
    dsimp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
end SumsDifferences.GridClosedForm
