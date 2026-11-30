-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:16.338401+00:00
-- url     : https://prove2.me/submissions/b4521c35-fbb0-4843-be7b-a1e1b37c8a5d

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_a9.hex_2a.Thm_SumsDifferences_GridClosedForm_B_nonneg
public import Theorems.hex_40.hex_b9.Thm_SumsDifferences_GridClosedForm_B_split

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k : ℕ) : 2 * Z (k + 1) ≤ Z k + Z (k + 2) := by
  have h1 := B_split 1 k
  have h2 := B_split 1 (k + 1)
  have h3 := B_split 2 k
  have := B_nonneg 3 k
  unfold Z; linarith
end SumsDifferences.GridClosedForm
