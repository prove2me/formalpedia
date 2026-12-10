-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.wheel_six_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:59:06.651753+00:00
-- url     : https://prove2.me/submissions/1fc1609e-41bd-4593-90dc-d2a76f23eafc

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

theorem solution :
    conductance (SimpleGraph.fromRel (fun i j : Fin 6 =>
      i.val = 0 ∨ (1 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 5 ∧ j.val = 1))) ≤ 5 / 9 := by
  unfold conductance
  rw [dif_pos (by decide)]
  decide +kernel
