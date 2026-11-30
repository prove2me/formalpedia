-- Prove2me | solution 1 for SZ.Slice.W_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T00:52:43.823813+00:00
-- url     : https://prove2.me/submissions/277ea02a-6285-4277-afe7-e270f533331c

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
namespace SZ.Slice
theorem _root_.solution (w₀ : ℝ) (k : ℕ) :
    S.W w₀ (k + 1) = (S.m : ℝ) * (S.W w₀ k - S.val (S.pick (S.W w₀ k))) := rfl
end SZ.Slice
