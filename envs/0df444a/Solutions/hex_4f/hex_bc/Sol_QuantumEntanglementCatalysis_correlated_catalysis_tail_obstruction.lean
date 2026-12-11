-- Prove2me | solution 1 for QuantumEntanglementCatalysis.correlated_catalysis_tail_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:35:41.066104+00:00
-- url     : https://prove2.me/submissions/275fec62-9264-4616-bc45-9d9c39cadc68

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (qd pd ck : Int)
    (htail : pd < qd) (hck : 0 < ck) :
    0 < 2 * (qd - pd) * ck ∧
    2 * (qd - pd) * ck < 4 * (qd - pd) * ck := by
  have hpos : 0 < (qd - pd) * ck := mul_pos_int (by omega) hck
  have h2 : 2 * (qd - pd) * ck = 2 * ((qd - pd) * ck) := by grind
  have h4 : 4 * (qd - pd) * ck = 4 * ((qd - pd) * ck) := by grind
  omega
