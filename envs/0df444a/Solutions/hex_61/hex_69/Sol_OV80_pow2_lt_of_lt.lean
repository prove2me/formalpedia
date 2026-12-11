-- Prove2me | solution 1 for OV80.pow2_lt_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:17:10.418185+00:00
-- url     : https://prove2.me/submissions/ec84ec1b-1885-4f99-9459-78e5dd815dd5

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ]
    if hab : a = b then
      subst hab
      have := Nat.two_pow_pos a
      omega
    else
      have := ih (by omega)
      have := Nat.two_pow_pos b
      omega
