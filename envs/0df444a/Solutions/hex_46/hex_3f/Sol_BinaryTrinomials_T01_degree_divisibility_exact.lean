-- Prove2me | solution 1 for BinaryTrinomials.T01_degree_divisibility_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:12:03.200577+00:00
-- url     : https://prove2.me/submissions/30c3bbef-2821-44de-8cde-7d0ebd7a5358

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_67.hex_71.Thm_BinaryTrinomials_pow4_mod3

open BinaryTrinomials

theorem solution (k : Nat) : 3 * m_deg k = pow4 k + 2 := by
  unfold m_deg
  have h := pow4_mod3 k
  omega
