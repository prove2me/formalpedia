-- Prove2me | solution 1 for StrassenSpectrumObstruction.listSum_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:41:31.486864+00:00
-- url     : https://prove2.me/submissions/57acd7ff-2051-407f-aa76-cb336e8f2097

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {S : Type} (R : StrassenSemiring S) :
    ∀ (xs ys : List S), listSum R (xs ++ ys) = R.add (listSum R xs) (listSum R ys)
  | [], ys => by simp [listSum, R.zero_add]
  | x :: xs, ys => by
      simp only [List.cons_append, listSum]
      rw [solution R xs ys, R.add_assoc]
