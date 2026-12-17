-- Prove2me | solution 1 for Sublemma.MO.mo_245556
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:32.020772+00:00
-- url     : https://prove2.me/submissions/c0696eec-1a21-4e1d-b8f2-4ba3b5a311c8

import Mathlib

set_option autoImplicit false


theorem solution :
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 1 * (n - 1)) = ∅) ∧
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 2 * (n - 1)) = {4, 6}) ∧
    ((Finset.Icc 2 300).filter (fun n => ¬ n.Prime ∧ Nat.totient n ∣ 3 * (n - 1)) = {9, 21, 65}) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
