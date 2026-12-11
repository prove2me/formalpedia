-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.latin_square_l3_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:58:36.59319+00:00
-- url     : https://prove2.me/submissions/f62bd0d5-22a9-45c6-ab37-a84ae8601f86

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge

open SrgQuantumRicciMasterEquation

theorem solution (n : Int) (hn : n ≥ 4) :
    let k := 3 * (n - 1)
    let lam := n
    let mu := 6
    -- Cleared by 4*mu = 24:
    let f24 (x : Int) := 4 * (x * x - lam * x) + (2 * k + lam) * mu - 4 * k + 4 * mu
    f24 (n - 3) = 6 * (3 * n + 6) ∧
    (n * n * n + 4) < (3 * n + 6) * n * n := by
  dsimp only
  have hn2 : n * n ≥ 16 := mul_ge_mul_of_ge hn hn (by omega) (by omega)
  have hgap : (2 * n + 6) * (n * n) ≥ 14 * 16 :=
    mul_ge_mul_of_ge (by omega : 2 * n + 6 ≥ 14) hn2 (by omega) (by omega)
  constructor
  · grind
  · have heq : (3 * n + 6) * n * n - (n * n * n + 4) = (2 * n + 6) * (n * n) - 4 := by grind
    omega
