-- Prove2me | solution 1 for SZ.Slice.U_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T01:42:27.616271+00:00
-- url     : https://prove2.me/submissions/ab735fec-ccbc-439c-9f4a-1c32e2bbb0c5

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_d1.hex_28.Def_SZ_Slice
import Theorems.hex_29.hex_ee.Thm_P2M_SZ_Slice_U_def__de67dd39ecba
import Theorems.hex_16.hex_91.Thm_SZ_Slice_m_sub_one_ne
import Theorems.hex_9a.hex_8a.Thm_SZ_Slice_M_mul

set_option autoImplicit false
open SZ
open Filter Topology
open SZ.Slice
variable (S : Slice)
namespace SZ.Slice
theorem _root_.solution : S.U = S.M * (1 + S.sq) := by
  refine mul_left_cancel₀ S.m_sub_one_ne ?_
  rw [S.U_def', ← S.M_mul]
  ring
end SZ.Slice
