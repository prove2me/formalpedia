-- Prove2me | solution 1 for SZ.Slice.M_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:25:36.440778+00:00
-- url     : https://prove2.me/submissions/36371fc3-8131-4518-9d01-6927fb0627e4

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_d1.hex_28.Def_SZ_Slice
import Theorems.hex_80.hex_77.Thm_SZ_Slice_e_cast_le
import Theorems.hex_44.hex_14.Thm_SZ_Slice_m_sub_one_pos
import Theorems.hex_9a.hex_8a.Thm_SZ_Slice_M_mul

set_option autoImplicit false
open SZ
open Filter Topology
open SZ.Slice
variable (S : Slice)
namespace SZ.Slice
theorem _root_.solution : S.M ≤ 1 := by
  have h := S.M_mul
  have h2 := S.e_cast_le
  have h3 := S.m_sub_one_pos
  nlinarith
end SZ.Slice
