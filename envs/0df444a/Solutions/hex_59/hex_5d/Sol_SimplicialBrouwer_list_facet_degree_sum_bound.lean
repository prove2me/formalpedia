-- Prove2me | solution 1 for SimplicialBrouwer.list_facet_degree_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:41:33.186987+00:00
-- url     : https://prove2.me/submissions/d9737bd4-3db9-48f7-889f-ab01da96194d

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5
import Theorems.hex_96.hex_82.Thm_SimplicialBrouwer_facet_incidence_bound

open SimplicialBrouwer

theorem solution :
    ∀ cs : List Int, 2 * sumList cs ≤ 2 * lenInt cs + sumTwoChoose2 cs
  | [] => by dsimp [sumList, lenInt, sumTwoChoose2]; omega
  | c :: cs => by
    have ih := solution cs
    have hc := facet_incidence_bound c
    dsimp [sumList, lenInt, sumTwoChoose2]
    omega
