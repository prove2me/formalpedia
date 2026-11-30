-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:59.675053+00:00
-- url     : https://prove2.me/submissions/4a94eeaa-3d7c-4485-bd57-6130844a514a

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_3d.hex_6d.Thm_SumsDifferences_GridClosedForm_B_zero_zero
public import Theorems.hex_b9.hex_fc.Thm_SumsDifferences_GridClosedForm_B_zero_succ
public import Theorems.hex_f4.hex_65.Thm_SumsDifferences_GridClosedForm_Z_eq

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution : Z 1 = 3 - exp 1 := by
  have h1 := Z_eq 1
  have h2 := B_zero_succ 0
  have h3 := B_zero_zero
  push_cast at h1 h2
  linarith
end SumsDifferences.GridClosedForm
