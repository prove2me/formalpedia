-- Prove2me | solution 2 for BinaryTrinomials.T15_four_prime_sieve_density_5_9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:14:05.384026+00:00
-- url     : https://prove2.me/submissions/db851dc0-06db-44d1-9f3a-48f7ad76574c

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    (List.filter (fun r => r % 3 == 1 || r % 6 == 5 || r % 9 == 2 || r % 18 == 4)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).length = 10 := by
  decide
