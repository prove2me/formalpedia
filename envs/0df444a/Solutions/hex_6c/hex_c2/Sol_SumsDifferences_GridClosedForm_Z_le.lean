-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:16.981394+00:00
-- url     : https://prove2.me/submissions/163e02d8-6529-4b6c-8cc4-dbbb6a4d34d7

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_a9.hex_2a.Thm_SumsDifferences_GridClosedForm_B_nonneg
public import Theorems.hex_b9.hex_fc.Thm_SumsDifferences_GridClosedForm_B_zero_succ
public import Theorems.hex_f4.hex_65.Thm_SumsDifferences_GridClosedForm_Z_eq

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k : ℕ) : Z k ≤ 1 / (k + 1) := by
  have hA : 0 ≤ B 0 (k + 1) := B_nonneg 0 (k + 1)
  rw [B_zero_succ] at hA
  rw [Z_eq, le_div_iff₀ (by positivity)]
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith
end SumsDifferences.GridClosedForm
