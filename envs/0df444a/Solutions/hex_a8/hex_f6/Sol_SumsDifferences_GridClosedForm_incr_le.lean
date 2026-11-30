-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.incr_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:51:37.199055+00:00
-- url     : https://prove2.me/submissions/c64e3f89-292f-4001-88e0-084adb9f2687

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k m : ℕ) : f (k + m + 1) - f (k + m) ≤ f (k + 1) - f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (k + m)
    rw [show k + (m + 1) + 1 = k + m + 2 by ring, show k + (m + 1) = k + m + 1 by ring]
    linarith
end SumsDifferences.GridClosedForm
