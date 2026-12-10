-- Prove2me | solution 1 for Cycbp.stepA_iterate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:52:35.70931+00:00
-- url     : https://prove2.me/submissions/2a673251-f95d-4344-9a3c-1fe8f3268747

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA
import Theorems.hex_22.hex_c6.Thm_Cycbp_stepA

open Cycbp SimpleGraph

theorem solution {k j i t : ℕ} (hk5 : 5 ≤ k) (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    (hi : j ≤ 2 * i + 1) (ht : j + 2 * (i + t) + 2 ≤ k) (H : HoldsArc k j i (by omega)) :
    HoldsArc k j (i + t) (by omega) := by
  induction t with
  | zero => exact H
  | succ n ih =>
    have h1 : j + 2 * (i + n) + 2 ≤ k := by omega
    have H' := ih h1 (by omega)
    have := @Cycbp.stepA k hk5 j (i + n) hj3 hjo (by omega) h1 H'
    simpa [Nat.add_assoc] using this
