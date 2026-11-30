-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.mono_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:17.92979+00:00
-- url     : https://prove2.me/submissions/0d247a5d-8d06-4fc1-8e51-652d93241269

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
theorem _root_.solution {h : ℕ → ℕ → ℝ} (hmx : ∀ i j, h i j ≤ h (i + 1) j) (j n : ℕ) : h 0 j ≤ h n j := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact ih.trans (hmx n j)
end SumsDifferences.GridClosedForm
