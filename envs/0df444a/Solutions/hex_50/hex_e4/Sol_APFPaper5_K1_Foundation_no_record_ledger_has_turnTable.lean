-- Prove2me | solution 1 for APFPaper5.K1.Foundation.no_record_ledger_has_turnTable
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:52:58.914999+00:00
-- url     : https://prove2.me/submissions/b4da0824-243c-498f-99b1-7e2feedd82af

import Theorems.hex_7c.hex_5d.Thm_APFPaper5_K1_Foundation_atomTable_triangle
import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
universe uW

private theorem turnTable_diag (x : ℝ) (i : Fin 3) : ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x i i = 1 := by
  show (if i = i then (1 : ℝ) else if i = 0 ∨ i = 0 then (1 + x) / 2 else x * x) = 1
  rw [if_pos rfl]

private theorem turnTable_01 (x : ℝ) : ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x 0 1 = (1 + x) / 2 := by
  show (if (0 : Fin 3) = 1 then (1 : ℝ) else if (0 : Fin 3) = 0 ∨ (1 : Fin 3) = 0 then (1 + x) / 2
    else x * x) = (1 + x) / 2
  rw [if_neg (by decide), if_pos (by decide)]

private theorem turnTable_02 (x : ℝ) : ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x 0 2 = (1 + x) / 2 := by
  show (if (0 : Fin 3) = 2 then (1 : ℝ) else if (0 : Fin 3) = 0 ∨ (2 : Fin 3) = 0 then (1 + x) / 2
    else x * x) = (1 + x) / 2
  rw [if_neg (by decide), if_pos (by decide)]

private theorem turnTable_12 (x : ℝ) : ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x 1 2 = x * x := by
  show (if (1 : Fin 3) = 2 then (1 : ℝ) else if (1 : Fin 3) = 0 ∨ (2 : Fin 3) = 0 then (1 + x) / 2
    else x * x) = x * x
  rw [if_neg (by decide), if_neg (by decide)]

private theorem turnTable_breaks_triangle (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x 0 0 < ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x 0 1 + ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x 0 2 - ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x 1 2 := by
  rw [turnTable_diag, turnTable_01, turnTable_02, turnTable_12]
  nlinarith

theorem solution {W : Type uW} [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (mark : Fin 3 → W → Bool) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    ¬ ∀ i j, atomTable w mark i j = ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x i j := by
  intro h
  have t := APFPaper5.K1.Foundation.atomTable_triangle w hw mark 0 1 2
  rw [h 0 1, h 0 2, h 1 2, h 0 0] at t
  exact absurd t (not_le.mpr (turnTable_breaks_triangle x h0 h1))
