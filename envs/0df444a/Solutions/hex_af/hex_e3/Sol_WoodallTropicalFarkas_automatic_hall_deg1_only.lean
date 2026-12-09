-- Prove2me | solution 1 for WoodallTropicalFarkas.automatic_hall_deg1_only
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:49:45.449694+00:00
-- url     : https://prove2.me/submissions/5cb279e2-28fb-498c-aec3-60ac56bcf8ff

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau a1 b : Int)
    (htau : tau >= 2) (hb : b >= 1) (hedge : a1 = tau * b) :
    a1 - b >= 1 := by
  have h1 : (tau - 1) * b >= 1 * 1 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have h2 : (tau - 1) * b = tau * b - b := by rw [Int.sub_mul, Int.one_mul]
  omega
