-- Prove2me | solution 1 for BarbaEhlichWojtas.t28_o6_conference_hessian_spectrum_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:54:42.710117+00:00
-- url     : https://prove2.me/submissions/dccb890f-b0c3-4e01-9ea6-b695140e9533

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- Spectrum on so(6) (dim 15): {4/25^[5], 8/5^[10]} -> trace = 420/25 = 84/5
    (5 : Int) * 4 + 10 * 40 = 420 ∧ (420 : Int) = 5 * 84 ∧ (5 : Int) + 10 = 15 := by
  decide
