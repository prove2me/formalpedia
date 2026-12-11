-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm15_s1_book_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:27:53.436269+00:00
-- url     : https://prove2.me/submissions/c9f2f006-57ca-4d9a-92a3-f15890970d5e

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (S x y z v1 w1 qbc t d : Int)
    (hsum : x + y + z = S)
    (hv : v1 + qbc ≤ y)
    (hw : w1 + qbc = z)
    (ht : t ≤ qbc)
    (hA : y + qbc ≤ d)
    (hC : x - v1 + w1 - 2 * t ≤ d) :
    S ≤ 3 * d := by omega
