-- Prove2me | solution 1 for GraphProductCore.blowup_closed_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:25:25.67085+00:00
-- url     : https://prove2.me/submissions/b73b036c-2370-4537-be9d-84e1df7343dd

import Theorems.hex_57.hex_96.Thm_GraphProductCore_blowup_decoupling_dim

open GraphProductCore

theorem solution (n m : Nat) (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (n - 1) + 1 + n * (m - 2) + (n - 1) + 1 = n * m := by
  have h := blowup_decoupling_dim n m hm
  omega
