-- Prove2me | solution 1 for QuantumDivergenceSynchronization.monge_hellinger_petz_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:42:19.583875+00:00
-- url     : https://prove2.me/submissions/62ba3bed-ddd8-4a92-8790-e52ae01b8d0d

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (pi pj qr qs : Int) (hp : pj < pi) (hq : qs < qr) :
    (2 * pi * qr - pi * pi - qr * qr)
      - (2 * pi * qs - pi * pi - qs * qs)
      - (2 * pj * qr - pj * pj - qr * qr)
      + (2 * pj * qs - pj * pj - qs * qs)
      = 2 * ((pi - pj) * (qr - qs)) ∧
    0 < 2 * ((pi - pj) * (qr - qs)) := by
  have hid : (2 * pi * qr - pi * pi - qr * qr)
      - (2 * pi * qs - pi * pi - qs * qs)
      - (2 * pj * qr - pj * pj - qr * qr)
      + (2 * pj * qs - pj * pj - qs * qs)
      = 2 * ((pi - pj) * (qr - qs)) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega
  have hpos : 0 < (pi - pj) * (qr - qs) := mul_pos_of_pos _ _ (by omega) (by omega)
  exact ⟨hid, by omega⟩
