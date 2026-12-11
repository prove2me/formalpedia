-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.paley_curvature_vs_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:59:16.76492+00:00
-- url     : https://prove2.me/submissions/5cdc2b9c-a045-48dd-beab-ffd823d6001f

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge

open SrgQuantumRicciMasterEquation

theorem solution (t : Int) (ht : t ≥ 2) :
    let q := 4 * t + 1
    let k := 2 * t
    -- 4*kappa*q = (t - 1)*q + 4 < k*q = 2t*q (so kappa < k/4 = half the lazy-walk gap bound)
    (t - 1) * q + 4 < k * q ∧
    -- And 4*kappa*q > (t - 1)*q (asymptotically kappa / (k/2) -> 1/4 as t -> oo!)
    (t - 1) * q < (t - 1) * q + 4 := by
  dsimp only
  have hq : 4 * t + 1 ≥ 9 := by omega
  have h1 : (t + 1) * (4 * t + 1) ≥ 3 * 9 :=
    mul_ge_mul_of_ge (by omega : t + 1 ≥ 3) hq (by omega) (by omega)
  have heq : 2 * t * (4 * t + 1) - ((t - 1) * (4 * t + 1) + 4) = (t + 1) * (4 * t + 1) - 4 := by grind
  exact ⟨by omega, by omega⟩
