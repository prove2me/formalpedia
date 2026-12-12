-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.taylor_graphs_universal_all_c2_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:28:42.632341+00:00
-- url     : https://prove2.me/submissions/c5e5597e-072f-464d-869e-dd2ab0ae8245

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (c2 k : Int)
    (hc2 : c2 ≥ 2) (hkl : k ≥ c2 + 1) (hku : k ≤ 3 * c2 - 1) :
    let v := 2 * (k + 1)
    let a1 := k - 1 - c2
    (2 * k * c2 - 4 * k + 4 * c2 - a1 * a1) * v > 4 * c2 ∧
    -- Concrete folded m = 4 boundary instances: J̄(8,4) (35,16,6,8) and ((1/2)Q_8)̄ (64,28,12,12)
    ((2 * (16 : Int) * 8 - 4 * 16 + 4 * 8 - 6 * 6) * 35 > 4 * 8) ∧
    ((2 * (28 : Int) * 12 - 4 * 28 + 4 * 12 - 12 * 12) * 64 > 4 * 12) := by
  dsimp only
  have hprod : (k - (c2 + 1)) * (3 * c2 - 1 - k) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hc2m1 : c2 * (c2 - 1) ≥ 2 := mul_ge_mul_of_ge hc2 (by omega : c2 - 1 ≥ 1) (by omega) (by omega)
  have hlin : 2 * (c2 * c2 + 2 * c2 - k - 1) ≥ 2 * (c2 * (c2 - 1)) := by
    have heq : 2 * (c2 * c2 + 2 * c2 - k - 1) - 2 * (c2 * (c2 - 1)) = 2 * (3 * c2 - 1 - k) := by grind
    omega
  have hcore : 2 * k * c2 - 4 * k + 4 * c2 - (k - 1 - c2) * (k - 1 - c2) ≥ 2 * (c2 * (c2 - 1)) := by
    have heq : 2 * k * c2 - 4 * k + 4 * c2 - (k - 1 - c2) * (k - 1 - c2)
               = (k - (c2 + 1)) * (3 * c2 - 1 - k) + 2 * (c2 * c2 + 2 * c2 - k - 1) := by grind
    omega
  have hv : 2 * (k + 1) ≥ 8 := by omega
  have hmul : (2 * k * c2 - 4 * k + 4 * c2 - (k - 1 - c2) * (k - 1 - c2)) * (2 * (k + 1))
              ≥ (2 * (c2 * (c2 - 1))) * 8 :=
    mul_ge_mul_of_ge hcore hv (by omega) (by omega)
  have hgap : (2 * (c2 * (c2 - 1))) * 8 - 4 * c2 = 4 * (c2 * (4 * c2 - 5)) := by grind
  have hpos : c2 * (4 * c2 - 5) ≥ 2 * 3 := mul_ge_mul_of_ge hc2 (by omega : 4 * c2 - 5 ≥ 3) (by omega) (by omega)
  refine ⟨by omega, by decide, by decide⟩
