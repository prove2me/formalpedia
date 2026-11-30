-- Prove2me | solution 1 for N4Code.Y3_implies_dRow2_le_13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:51.161168+00:00
-- url     : https://prove2.me/submissions/3f195438-cda3-4927-ae56-5c15ae1a0551

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hy : Y3 C t y) : dRow C 2 y ≤ dRow C 1 y ∧ dRow C 2 y ≤ dRow C 3 y := by
  have hOle1 : dO C y ≤ dRow C 1 y := by
    unfold dO
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hOle3 : dO C y ≤ dRow C 3 y := by
    unfold dO
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hdP : dP C y = dO C y := hy.2.2
  constructor
  · rw [← hdP] at hOle1
    simpa [dP, dRow, row2] using hOle1
  · rw [← hdP] at hOle3
    simpa [dP, dRow, row2] using hOle3
end N4Code
