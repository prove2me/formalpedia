-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.triangular_tn_all_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:57:44.614609+00:00
-- url     : https://prove2.me/submissions/9c53e750-8e86-4781-8a71-0a461d92b0c6

import Theorems.hex_68.hex_9f.Thm_SrgQuantumRicciMasterEquation_mul_ge_mul_of_ge

open SrgQuantumRicciMasterEquation

theorem solution (n : Int) (hn : n ≥ 4) :
    let k := 2 * (n - 2)
    let lam := n - 2
    let mu := 4
    let f16 (x : Int) := 4 * (x * x - lam * x) + (2 * k + lam) * mu - 4 * k + 4 * mu
    -- Exact BSM eigenvalues (multiplied by 16):
    f16 (n - 4) = 4 * (n + 6) ∧
    f16 0 = 4 * (3 * n - 2) ∧
    f16 (-2) = 4 * (5 * n - 2) ∧
    -- Strict dominance over ceiling (n - 2)/4 + 2/(n(n-1)) cleared by 4*n*(n-1):
    (n - 2) * n * (n - 1) + 8 < (n + 6) * n * (n - 1) ∧
    n + 6 ≤ 3 * n - 2 ∧
    3 * n - 2 < 5 * n - 2 := by
  dsimp only
  have hv : n * (n - 1) ≥ 12 :=
    mul_ge_mul_of_ge hn (by omega : n - 1 ≥ 3) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · grind
  · have heq : (n + 6) * n * (n - 1) - (n - 2) * n * (n - 1) = 8 * (n * (n - 1)) := by grind
    omega
  · omega
  · omega
