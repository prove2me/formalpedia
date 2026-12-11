-- Prove2me | solution 2 for BarbaEhlichWojtas.t32_conference_vs_grover_l4_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:55:43.872979+00:00
-- url     : https://prove2.me/submissions/f038418e-082d-4a18-a5e6-465d846bdfe7

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- Exact ordering across small dimensions: 1 (H_4) < 57/50 (O_15^*) < 29/25 (G_5) < 6/5 (C_6) < 11/9 (G_3)
    (50 : Int) < 57 ∧
    (57 : Int) * 25 < 29 * 50 ∧
    (29 : Int) * 5 < 6 * 25 ∧
    (6 : Int) * 9 < 11 * 5 := by
  decide
