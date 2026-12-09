-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_1_scaledInv_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:31:42.065009+00:00
-- url     : https://prove2.me/submissions/9044791e-3359-4c7d-970d-5975c9bea649

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_ea.hex_d2.Thm_CriticalSparseQ2_intSum_congr

open CriticalSparseQ2

theorem solution (d : Nat) (S : Int) (U : Nat → Nat → Int) (i j : Nat) :
    scaledInv d S U i j = scaledInv d S U j i := by
  unfold scaledInv rowDot delta
  have h1 : intSum d (fun k => U i k * U j k) = intSum d (fun k => U j k * U i k) :=
    intSum_congr d _ _ (fun k _ => Int.mul_comm _ _)
  rw [h1]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']
