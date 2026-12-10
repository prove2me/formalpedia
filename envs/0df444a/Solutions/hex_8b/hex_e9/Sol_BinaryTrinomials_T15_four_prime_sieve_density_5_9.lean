-- Prove2me | solution 1 for BinaryTrinomials.T15_four_prime_sieve_density_5_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:06:21.619662+00:00
-- url     : https://prove2.me/submissions/750c9c5b-b4d0-4141-87a4-165087f0b02b

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    (List.filter (fun r => r % 3 == 1 || r % 6 == 5 || r % 9 == 2 || r % 18 == 4)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).length = 10 := by
  decide +kernel
