-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.B_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:09:17.07231+00:00
-- url     : https://prove2.me/submissions/d0439f6b-b676-4f5f-80ff-3381c1fe19d6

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
theorem _root_.solution (m k : ℕ) : 0 ≤ B m k := by
  unfold B
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h0 : 0 ≤ t := ht.1
  positivity
end SumsDifferences.GridClosedForm
