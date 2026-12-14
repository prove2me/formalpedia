-- Prove2me | solution 3 for SZ.Slice.w0_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.089113+00:00
-- url     : https://prove2.me/submissions/5ecd710d-2c28-41c4-8c8b-8bfc39ddc79e

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_d1.hex_28.Def_SZ_Slice
set_option autoImplicit false
open SZ
open Filter Topology
open SZ.Slice
variable (S : Slice)
variable {S}
set_option maxHeartbeats 120000
theorem solution (S : Slice) (j k₀ : ℤ) : S.w0 j k₀ = (S.m : ℝ) * S.sigma j k₀ := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
