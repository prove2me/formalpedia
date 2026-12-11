-- Prove2me | solution 1 for QuantumThermomajorization.hga_mean_chain_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:28:28.0286+00:00
-- url     : https://prove2.me/submissions/b3fca549-3291-4d4f-9a2d-cd1cbb2ed609

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int
import Theorems.hex_4d.hex_cd.Thm_QuantumThermomajorization_sq_nonneg_int

open QuantumThermomajorization

theorem solution (ga gb : Int) (hgb : 0 < gb) (hab : gb ≤ ga) :
    -- A^2 - G^2 = ((ga - gb)/2)^2:
    (ga + gb) * (ga + gb) - 4 * ga * gb = (ga - gb) * (ga - gb) ∧
    4 * ga * gb ≤ (ga + gb) * (ga + gb) ∧
    -- G^2 - H^2 = ga*gb*(ga - gb)^2 / (ga + gb)^2:
    ga * gb * ((ga + gb) * (ga + gb)) - (2 * ga * gb) * (2 * ga * gb)
      = ga * gb * ((ga - gb) * (ga - gb)) ∧
    (2 * ga * gb) * (2 * ga * gb) ≤ ga * gb * ((ga + gb) * (ga + gb)) := by
  have hsq : 0 ≤ (ga - gb) * (ga - gb) := sq_nonneg_int (ga - gb)
  have hgab : 0 < ga * gb := mul_pos_int (by omega) hgb
  have hnn : 0 ≤ (ga * gb) * ((ga - gb) * (ga - gb)) := Int.mul_nonneg (by omega) hsq
  have hid1 : (ga + gb) * (ga + gb) - 4 * ga * gb = (ga - gb) * (ga - gb) := by grind
  have hid2 : ga * gb * ((ga + gb) * (ga + gb)) - (2 * ga * gb) * (2 * ga * gb)
      = (ga * gb) * ((ga - gb) * (ga - gb)) := by grind
  exact ⟨hid1, by omega, hid2, by omega⟩
