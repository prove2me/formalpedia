-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_rec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:34.803047+00:00
-- url     : https://prove2.me/submissions/76ceba7f-8c28-4a1c-88b8-dcf7a61144d6

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_b9.hex_fc.Thm_SumsDifferences_GridClosedForm_B_zero_succ
public import Theorems.hex_f4.hex_65.Thm_SumsDifferences_GridClosedForm_Z_eq

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k : ℕ) : Z (k + 2) = (k + 4) * Z (k + 1) - (k + 1) * Z k := by
  have e0 := Z_eq k
  have e1 := Z_eq (k + 1)
  have e2 := Z_eq (k + 2)
  have a1 := B_zero_succ k
  have a2 := B_zero_succ (k + 1)
  push_cast at e0 e1 e2 a1 a2
  rw [e0, e1, e2, a2, a1]
  ring
end SumsDifferences.GridClosedForm
