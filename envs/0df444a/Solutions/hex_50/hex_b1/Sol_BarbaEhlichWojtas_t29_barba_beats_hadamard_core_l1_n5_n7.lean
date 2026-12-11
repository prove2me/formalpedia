-- Prove2me | solution 1 for BarbaEhlichWojtas.t29_barba_beats_hadamard_core_l1_n5_n7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:54:53.960921+00:00
-- url     : https://prove2.me/submissions/4dc5d51a-a75c-4a67-8b3c-662ea193d4b0

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- For odd N >= 3, Barba bound sqrt(2N-1) + (N-1)sqrt(N-1) > 1 + (N-1)sqrt(N+1)
    -- At N=5: 11 > 1 + 4 sqrt(6) <=> 10 > 4 sqrt(6) <=> 100 > 96!
    -- At N=3: sqrt(5) + 2 sqrt(2) > 5 <=> 13 + 4 sqrt(10) > 25 <=> 4 sqrt(10) > 12 <=> 160 > 144!
    (10 : Int) * 10 > 16 * 6 ∧ (16 : Int) * 10 > 12 * 12 := by
  decide
