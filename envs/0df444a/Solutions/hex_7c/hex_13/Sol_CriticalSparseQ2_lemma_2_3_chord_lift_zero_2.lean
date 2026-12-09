-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_3_chord_lift_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:07:14.044451+00:00
-- url     : https://prove2.me/submissions/d993fa07-c168-4408-a223-fbb65891e634

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_ea.hex_d2.Thm_CriticalSparseQ2_intSum_congr

open CriticalSparseQ2

theorem solution (d a b : Nat) (hab : a ≠ b) (U : Nat → Nat → Int) :
    rowDot (d + 1) (chordLift d a b U) a b = 0 := by
  unfold rowDot
  simp only [intSum]
  have hprev : intSum d (fun k => chordLift d a b U a k * chordLift d a b U b k) = rowDot d U a b :=
    intSum_congr d _ _ (fun k hk => by simp [chordLift, hk])
  rw [hprev]
  have hba : b ≠ a := Ne.symm hab
  simp [chordLift, hba]
  omega
