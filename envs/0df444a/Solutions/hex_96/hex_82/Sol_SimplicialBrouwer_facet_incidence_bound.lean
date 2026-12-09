-- Prove2me | solution 1 for SimplicialBrouwer.facet_incidence_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:41:21.8086+00:00
-- url     : https://prove2.me/submissions/6115e0fb-40e6-41c9-9f4d-423b204b4870

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5
import Theorems.hex_79.hex_5d.Thm_SimplicialBrouwer_facet_incidence_identity

open SimplicialBrouwer

theorem solution (c : Int) : 2 * c ≤ 2 + twoChoose2 c := by
  have hid := facet_incidence_identity c
  have hnn : 0 ≤ (c - 1) * (c - 2) := by
    by_cases h1 : c ≤ 1
    · have a : 0 ≤ 1 - c := by omega
      have b : 0 ≤ 2 - c := by omega
      have heq : (c - 1) * (c - 2) = (1 - c) * (2 - c) := by
        have e1 : c - 1 = -(1 - c) := by omega
        have e2 : c - 2 = -(2 - c) := by omega
        rw [e1, e2, Int.neg_mul_neg]
      rw [heq]
      exact Int.mul_nonneg a b
    · have a : 0 ≤ c - 1 := by omega
      have b : 0 ≤ c - 2 := by omega
      exact Int.mul_nonneg a b
  omega
