-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.pos_mul_nonneg_imp_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T11:04:48.779324+00:00
-- url     : https://prove2.me/submissions/b8d7945b-ca92-4d3b-9fe5-3c609df7de9e

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  by_cases hb : 0 ≤ b
  · exact hb
  · have hneg : a * b < 0 := Int.mul_neg_of_pos_of_neg ha (by omega)
    omega
