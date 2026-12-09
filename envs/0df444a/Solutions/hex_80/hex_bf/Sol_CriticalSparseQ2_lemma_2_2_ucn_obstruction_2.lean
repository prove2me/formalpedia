-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_2_ucn_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:05:50.296053+00:00
-- url     : https://prove2.me/submissions/bfe377a1-28f0-470a-912a-f15d4127db3c

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_52.hex_c6.Thm_CriticalSparseQ2_intSum_single

open CriticalSparseQ2

theorem solution (n u v w : Nat) (Q : Nat → Nat → Int)
    (hw : w < n)
    (hQ2_zero : intSum n (fun t => Q u t * Q t v) = 0)
    (huniq : ∀ t, t < n → t ≠ w → Q u t * Q t v = 0)
    (hprod_ne : Q u w * Q w v ≠ 0) : False := by
  have hsum := intSum_single n w (fun t => Q u t * Q t v) hw huniq
  rw [hsum] at hQ2_zero
  exact hprod_ne hQ2_zero
