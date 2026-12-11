-- Prove2me | solution 1 for BarbaEhlichWojtas.t30_ew_n14_strict_bifurcation_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:55:10.745691+00:00
-- url     : https://prove2.me/submissions/a8b93998-73c6-4b84-93e0-13071dec3b52

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- ||Q_14||_1 = 24 sqrt(3) + 2 sqrt(26) > 14 * sqrt(13) = ||C_14 / sqrt(13)||_1
    -- Square both sides: (24sqrt(3)+2sqrt(26))^2 = 1728 + 104 + 96 sqrt(78) = 1832 + 96 sqrt(78) vs 196*13 = 2548
    -- <=> 96 sqrt(78) > 716 <=> 9216 * 78 = 718848 > 512656 = 716^2!
    (96 : Int) * 96 * 78 > 716 * 716 ∧ (1728 : Int) + 104 = 1832 ∧ (2548 : Int) - 1832 = 716 := by
  decide
