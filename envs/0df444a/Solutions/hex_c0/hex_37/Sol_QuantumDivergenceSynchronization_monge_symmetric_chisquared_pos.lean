-- Prove2me | solution 1 for QuantumDivergenceSynchronization.monge_symmetric_chisquared_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:43:27.403113+00:00
-- url     : https://prove2.me/submissions/669549c6-9cb1-40fe-9fc0-1d41f431be65

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (a1 a2 b1 b2 : Int)
    (ha : a2 < a1) (ha2 : 0 < a2) (hb : b2 < b1) (hb2 : 0 < b2) :
    0 < 4 * ((a1 - a2) * (b1 - b2)) *
      (a1 * b1 * a2 + a1 * b1 * b2 + a1 * a2 * b2 + a2 * b1 * b2) := by
  have ha1 : 0 < a1 := by omega
  have hb1 : 0 < b1 := by omega
  have hp1 : 0 < (a1 - a2) * (b1 - b2) := mul_pos_of_pos _ _ (by omega) (by omega)
  have t1 : 0 < a1 * b1 * a2 := mul_pos_of_pos _ _ (mul_pos_of_pos _ _ ha1 hb1) ha2
  have t2 : 0 < a1 * b1 * b2 := mul_pos_of_pos _ _ (mul_pos_of_pos _ _ ha1 hb1) hb2
  have t3 : 0 < a1 * a2 * b2 := mul_pos_of_pos _ _ (mul_pos_of_pos _ _ ha1 ha2) hb2
  have t4 : 0 < a2 * b1 * b2 := mul_pos_of_pos _ _ (mul_pos_of_pos _ _ ha2 hb1) hb2
  have hsum : 0 < a1 * b1 * a2 + a1 * b1 * b2 + a1 * a2 * b2 + a2 * b1 * b2 := by omega
  exact mul_pos_of_pos _ _ (by omega) hsum
