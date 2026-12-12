-- Prove2me | solution 1 for QuditBH.odd_matching_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:00:47.523308+00:00
-- url     : https://prove2.me/submissions/2f8d09e0-aee6-47c3-9b2a-55bb732e4eee

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_f7.hex_7a.Thm_QuditBH_mod_add_cancel_left

open QuditBH

theorem solution (K u v1 v2 : Nat)
    (hv1 : v1 < K) (hv2 : v2 < K)
    (hcol : oddEdgeColor K u v1 = oddEdgeColor K u v2) : v1 = v2 :=
  mod_add_cancel_left K u v1 v2 hv1 hv2 hcol
