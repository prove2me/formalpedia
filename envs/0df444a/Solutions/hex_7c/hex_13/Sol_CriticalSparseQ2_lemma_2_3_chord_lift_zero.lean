-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_3_chord_lift_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:37:32.697844+00:00
-- url     : https://prove2.me/submissions/b0ad2f02-061d-403f-96a7-9b4fe95f294f

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open CriticalSparseQ2

theorem chord_congr_aux (d a b i j : Nat) (U : Nat → Nat → Int) :
    ∀ m, m ≤ d → intSum m (fun k => chordLift d a b U i k * chordLift d a b U j k)
      = intSum m (fun k => U i k * U j k) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [intSum]
    rw [ih (by omega)]
    simp [chordLift, show m < d by omega]

theorem chord_split_aux (d a b i j : Nat) (U : Nat → Nat → Int) :
    rowDot (d + 1) (chordLift d a b U) i j
      = rowDot d U i j + chordLift d a b U i d * chordLift d a b U j d := by
  unfold rowDot
  simp only [intSum]
  rw [chord_congr_aux d a b i j U d le_rfl]

theorem solution (d a b : Nat) (hab : a ≠ b) (U : Nat → Nat → Int) :
    rowDot (d + 1) (chordLift d a b U) a b = 0 := by
  rw [chord_split_aux]
  simp [chordLift, hab, Ne.symm hab]
