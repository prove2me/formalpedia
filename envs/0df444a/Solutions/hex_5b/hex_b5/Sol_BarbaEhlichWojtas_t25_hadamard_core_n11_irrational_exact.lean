-- Prove2me | solution 1 for BarbaEhlichWojtas.t25_hadamard_core_n11_irrational_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:53:58.474603+00:00
-- url     : https://prove2.me/submissions/c276f0a7-5183-454a-8985-24ee2deda55f

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- s=3 (N=11): ||O_11^*||_4^4 = (493 - 40 sqrt(3)) / 363
    -- (2sqrt(3)-1)^2 = 13 - 4sqrt(3) -> ^4 = 217 - 104sqrt(3) -> *15 = 3255 - 1560sqrt(3)
    -- (5+sqrt(3))^2 = 28 + 10sqrt(3) -> ^4 = 1084 + 560sqrt(3) -> *2 = 2168 + 1120sqrt(3)
    -- Sum = 5423 - 440 sqrt(3) = 11 * (493 - 40 sqrt(3)), divided by 3 * 1331 = 11 * 363!
    (15 : Int) * 217 + 2 * 1084 = 11 * 493 ∧
    (15 : Int) * (-104) + 2 * 560 = 11 * (-40) ∧
    (3 : Int) * 1331 = 11 * 363 := by
  decide
