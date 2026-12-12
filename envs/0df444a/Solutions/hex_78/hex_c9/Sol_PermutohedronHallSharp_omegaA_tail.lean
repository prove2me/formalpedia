-- Prove2me | solution 1 for PermutohedronHallSharp.omegaA_tail
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:28:36.557867+00:00
-- url     : https://prove2.me/submissions/7a191ffd-6777-4fb2-af16-fe1550790996

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution (s : Nat) (hs : s ≥ 6) :
    omegaA s = 150 * (Int.ofNat s - 1) := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | _ + 6 => rfl
