-- Prove2me | solution 1 for YMAdjointStringBreaking.noncube_surface_eight_floor_shifted_cube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:29:09.280516+00:00
-- url     : https://prove2.me/submissions/b147cd81-5bd1-4b00-9bdc-52c365fbc90e

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (y0 y1 : Nat)
    (h0 : 3 <= y0) (h1 : 3 <= y1) : 8 <= 4 + y0 + y1 := by
  have h10 : 10 <= 4 + y0 + y1 := Nat.add_le_add (Nat.add_le_add_left h0 4) h1
  exact Nat.le_trans (Nat.le_trans (Nat.le_succ 8) (Nat.le_succ 9)) h10
