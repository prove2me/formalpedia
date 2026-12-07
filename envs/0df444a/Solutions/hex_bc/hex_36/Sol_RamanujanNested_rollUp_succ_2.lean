-- Prove2me | solution 2 for RamanujanNested.rollUp_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:03:52.047975+00:00
-- url     : https://prove2.me/submissions/ccfc6b18-bbf8-49d4-b06c-3aebe04144f9

module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
set_option autoImplicit true
@[expose] public section
open RamanujanNested
theorem solution (a : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    rollUp a T (n + 1) = Real.sqrt (1 + a 1 * rollUp (fun k => a (k + 1)) T n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
