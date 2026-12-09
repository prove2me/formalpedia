-- Prove2me | solution 1 for SimplicialBrouwer.facet_degree_sum_from_packing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:41:49.740159+00:00
-- url     : https://prove2.me/submissions/bd42226a-66c1-4924-95fc-f551d574e6dd

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5
import Theorems.hex_59.hex_5d.Thm_SimplicialBrouwer_list_facet_degree_sum_bound

open SimplicialBrouwer

theorem solution (cs : List Int) (k : Int)
    (hpack : sumTwoChoose2 cs ≤ k * (k - 1)) :
    2 * sumList cs ≤ 2 * lenInt cs + k * (k - 1) := by
  have hb := list_facet_degree_sum_bound cs
  omega
