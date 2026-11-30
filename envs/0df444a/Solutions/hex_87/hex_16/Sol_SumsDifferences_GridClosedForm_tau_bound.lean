-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.tau_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:15.121262+00:00
-- url     : https://prove2.me/submissions/5acbec61-3af0-42a1-ab55-f996790b0d5b

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_08.hex_f9.Thm_SumsDifferences_GridClosedForm_tau_succ
public import Theorems.hex_a8.hex_f6.Thm_SumsDifferences_GridClosedForm_incr_le

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (m : ℕ) : tau f (m + 1) ≤ m * ((f 1 - f 0) - (f (m + 2) - f (m + 1))) := by
  induction m with
  | zero => simp [tau]
  | succ m ih =>
    rw [tau_succ f (m + 1)]
    have h1 := hf (m + 1)
    have h2 := incr_le hf 0 (m + 1)
    simp only [zero_add] at h2
    push_cast
    rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring]
    rw [show m + 1 + 1 = m + 2 by ring] at h1
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
end SumsDifferences.GridClosedForm
