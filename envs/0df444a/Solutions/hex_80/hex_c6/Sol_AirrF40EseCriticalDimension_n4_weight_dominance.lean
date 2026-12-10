-- Prove2me | solution 1 for AirrF40EseCriticalDimension.n4_weight_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:46:57.351361+00:00
-- url     : https://prove2.me/submissions/25fcebdb-19ae-42d1-ad7d-f8982103456f

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (nu1 nu2 : Nat) (hlt : nu1 < nu2) :
    nu2 * (nu2 * nu2 - nu1 * nu1) > nu1 * (nu2 * nu2 - nu1 * nu1) := by
  have hsq : nu1 * nu1 < nu2 * nu2 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  have hpos : nu2 * nu2 - nu1 * nu1 > 0 := by omega
  exact Nat.mul_lt_mul_of_pos_right hlt hpos
