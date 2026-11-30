-- Prove2me | solution 1 for SZ.W_ne_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:36:57.374189+00:00
-- url     : https://prove2.me/submissions/7a03cd5b-2f00-4712-bbb1-2dc10d55d395

import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_49.hex_5a.Def_SZ_CoverGame
import Theorems.hex_5b.hex_26.Thm_SZ_W_ne_val

set_option autoImplicit false
open SZ
open Filter Topology
namespace SZ
theorem _root_.solution (k : ℕ) : W k ≠ 3 := by
  have h := W_ne_val k (p := 3) (q := 0) (by norm_num)
  simpa using h
end SZ
