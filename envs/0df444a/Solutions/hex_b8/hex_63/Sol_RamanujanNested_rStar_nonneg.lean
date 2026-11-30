-- Prove2me | solution 1 for RamanujanNested.rStar_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:57:13.456843+00:00
-- url     : https://prove2.me/submissions/c131aa04-641b-4cdc-8906-e23eef62122f

module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {A : ℝ} (hA : 0 ≤ A) : 0 ≤ rStar A := by
  unfold rStar
  have h4 : (0 : ℝ) ≤ A ^ 2 + 4 := by positivity
  have := Real.sqrt_nonneg (A ^ 2 + 4)
  linarith
end RamanujanNested
