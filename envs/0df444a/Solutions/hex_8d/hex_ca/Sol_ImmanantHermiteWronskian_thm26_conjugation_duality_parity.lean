-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm26_conjugation_duality_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:38:49.176458+00:00
-- url     : https://prove2.me/submissions/3b16fa47-badb-4d07-a35a-371aefe6d040

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (w k : Nat) (hk : 2 * k ≤ w) :
    w - (w - 2 * k) = 2 * k := by
  omega
