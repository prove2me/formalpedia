-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.conference_and_paley_unconditional_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:56:37.453322+00:00
-- url     : https://prove2.me/submissions/a4255eb1-308e-45e0-9a81-d01a5ec3e608

import Theorems.hex_51.hex_98.Thm_SrgQuantumRicciMasterEquation_sq_nonneg_int

open SrgQuantumRicciMasterEquation

theorem solution (t : Int) (ht : t ≥ 2) :
    let v := 4 * t + 1
    let k := 2 * t
    let lam := t - 1
    let mu := t
    (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v > 4 * mu := by
  dsimp only
  have hm : t - 2 ≥ 0 := by omega
  let m := t - 2
  have ht_eq : t = m + 2 := by omega
  have hm2 : m * m ≥ 0 := sq_nonneg_int m
  have hm3 : m * m * m ≥ 0 := Int.mul_nonneg hm2 hm
  have hd : (2 * (2 * t) * t - 4 * (2 * t) + 4 * t - (t - 1) * (t - 1)) * (4 * t + 1) - 4 * t
      = 12 * (m * m * m) + 67 * (m * m) + 114 * m + 55 := by
    rw [ht_eq]; grind
  omega
