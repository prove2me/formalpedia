-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.symplectic_polar_sp2mq_unconditional_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:57:10.94221+00:00
-- url     : https://prove2.me/submissions/98a9d39e-abc7-4cc6-9127-1cab77bf9f6e

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge
import Theorems.hex_51.hex_98.Thm_SrgQuantumRicciMasterEquation_sq_nonneg_int

open SrgQuantumRicciMasterEquation

theorem solution (q mu v : Int)
    (hq : q ≥ 2) (hmu : mu ≥ 3) (hv : v ≥ 15) :
    let k := q * mu
    let lam := mu - 2
    (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v > 4 * mu := by
  dsimp only
  let a := q - 2
  let b := mu - 3
  have ha : a ≥ 0 := by omega
  have hb : b ≥ 0 := by omega
  have hq_eq : q = a + 2 := by omega
  have hmu_eq : mu = b + 3 := by omega
  have hb2 : b * b ≥ 0 := sq_nonneg_int b
  have hab : a * b ≥ 0 := Int.mul_nonneg ha hb
  have hab2 : a * (b * b) ≥ 0 := Int.mul_nonneg ha hb2
  have hinner : 2 * (q * mu) * mu - 4 * (q * mu) + 4 * mu - (mu - 2) * (mu - 2)
      = 2 * (a * (b * b)) + 8 * (a * b) + 6 * a + 3 * (b * b) + 18 * b + 23 := by
    rw [hq_eq, hmu_eq]; grind
  have hge : 2 * (q * mu) * mu - 4 * (q * mu) + 4 * mu - (mu - 2) * (mu - 2) ≥ 4 * mu := by
    have hdiff : 2 * (a * (b * b)) + 8 * (a * b) + 6 * a + 3 * (b * b) + 18 * b + 23 - 4 * (b + 3)
        = 2 * (a * (b * b)) + 8 * (a * b) + 6 * a + 3 * (b * b) + 14 * b + 11 := by grind
    rw [hinner, hmu_eq]; omega
  have hmul : (2 * (q * mu) * mu - 4 * (q * mu) + 4 * mu - (mu - 2) * (mu - 2)) * v ≥ (4 * mu) * 15 :=
    mul_ge_mul_of_ge hge hv (by omega) (by omega)
  omega
