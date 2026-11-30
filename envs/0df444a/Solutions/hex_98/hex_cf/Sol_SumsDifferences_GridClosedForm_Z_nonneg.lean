-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:14.979561+00:00
-- url     : https://prove2.me/submissions/7144f99a-e1ba-402d-adaf-88a0eb31e5f1

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_a9.hex_2a.Thm_SumsDifferences_GridClosedForm_B_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k : ℕ) : 0 ≤ Z k := B_nonneg 1 k
end SumsDifferences.GridClosedForm
