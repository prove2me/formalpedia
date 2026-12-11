-- Prove2me | solution 1 for ParityEntropyCodeV3.sumRange_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:55:23.291714+00:00
-- url     : https://prove2.me/submissions/55b614f3-7ef5-4374-9795-36057741e351

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (m : Nat) (f g : Nat -> Int)
    (h : ∀ x, x < m -> f x = g x) : sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]
