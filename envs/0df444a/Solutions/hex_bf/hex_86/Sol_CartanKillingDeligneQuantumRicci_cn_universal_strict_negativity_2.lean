-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.cn_universal_strict_negativity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:32:51.293071+00:00
-- url     : https://prove2.me/submissions/875ada60-12ed-48f4-899a-fcc8d034ed3a

import Theorems.hex_85.hex_d3.Thm_CartanKillingDeligneQuantumRicci_mul_ge_mul_of_ge

open CartanKillingDeligneQuantumRicci

theorem solution (n : Int) (hn : n ≥ 2) :
    -(n * n + n - 4) < 0 ∧
    -n * (n + 1) < -(n * n + n - 4) ∧
    n * (n + 1) < (n + 1) * (n + 2) ∧
    -(n * n + n - 4) < (4 * n - 5) * n * (n + 1) ∧
    4 * n - 5 < 8 * n - 9 := by
  have hV : n * (n + 1) ≥ 6 := mul_ge_mul_of_ge hn (by omega : n + 1 ≥ 3) (by omega) (by omega)
  have hVe : n * n + n = n * (n + 1) := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have h1 : -n * (n + 1) = -(n * n + n) := by grind
    omega
  · have h1 : (n + 1) * (n + 2) - n * (n + 1) = 2 * (n + 1) := by grind
    omega
  · have h1 : (4 * n - 5) * (n * (n + 1)) ≥ 3 * 6 :=
      mul_ge_mul_of_ge (by omega : 4 * n - 5 ≥ 3) hV (by omega) (by omega)
    have h2 : (4 * n - 5) * n * (n + 1) = (4 * n - 5) * (n * (n + 1)) := by grind
    omega
  · omega
