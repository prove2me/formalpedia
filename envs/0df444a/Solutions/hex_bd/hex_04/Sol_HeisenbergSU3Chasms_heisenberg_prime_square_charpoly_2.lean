-- Prove2me | solution 2 for HeisenbergSU3Chasms.heisenberg_prime_square_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:05:24.657327+00:00
-- url     : https://prove2.me/submissions/fb2065f3-afaf-4133-b5ac-bbdbafaa9c9f

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (p lam : Rat) :
    let c0 := (p * p + 2) / 2
    let n1 := p * (p - 1)
    let n2 := p - 1
    let detQ := (c0 - 2 * n1 - lam) * (c0 - lam) - 4 * n1 * n2
    detQ = (lam + (p * p - 2 * p - 2) / 2) * (lam + (p * p - 2 * p - 2) / 2) -
           (p - 1) * (p - 1) * p * (p + 4) := by
  grind
