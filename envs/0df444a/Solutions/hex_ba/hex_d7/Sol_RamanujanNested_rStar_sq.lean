-- Prove2me | solution 1 for RamanujanNested.rStar_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:55:19.903186+00:00
-- url     : https://prove2.me/submissions/e1d9d7dc-15ef-42b1-9b6c-a282a906022c

module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (A : ℝ) : (rStar A) ^ 2 = 1 + A * rStar A := by
  have hsq : Real.sqrt (A ^ 2 + 4) ^ 2 = A ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have expand :
      ((A + Real.sqrt (A ^ 2 + 4)) / 2) ^ 2 -
          (1 + A * ((A + Real.sqrt (A ^ 2 + 4)) / 2)) =
        (Real.sqrt (A ^ 2 + 4) ^ 2 - (A ^ 2 + 4)) / 4 := by ring
  rw [hsq] at expand
  unfold rStar
  linarith [expand]
end RamanujanNested
