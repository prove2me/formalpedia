-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:36:18.379478+00:00
-- url     : https://prove2.me/submissions/4dc998a8-9211-4cf4-a2e7-f19f35ecbf3b

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_bc.hex_67.Thm_SumsDifferences_GridClosedForm_Z_rec
public import Theorems.hex_61.hex_42.Thm_SumsDifferences_GridClosedForm_Z_convex

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (m : ℕ) : (m + 1) * Z (m + 1) ≤ (m + 3) * Z (m + 2) := by
  have hc := Z_convex (m + 1)
  have hr := Z_rec (m + 1)
  push_cast at hr
  linarith
end SumsDifferences.GridClosedForm
