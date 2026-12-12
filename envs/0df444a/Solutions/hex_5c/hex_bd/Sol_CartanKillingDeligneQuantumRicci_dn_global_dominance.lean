-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.dn_global_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:33:24.924864+00:00
-- url     : https://prove2.me/submissions/636dd4d8-18c8-46f5-ad11-5d0d5b28ccdc

import Theorems.hex_85.hex_d3.Thm_CartanKillingDeligneQuantumRicci_mul_ge_mul_of_ge

open CartanKillingDeligneQuantumRicci

theorem solution (n : Int) (hn : n ≥ 4) :
    let V := 2 * n * (n - 1)
    (2 * n - 5) * V + 4 < (2 * n - 1) * V ∧
    (2 * n - 5) * V + 4 < (6 * n - 17) * V ∧
    (6 * n - 17) * V < (6 * n - 5) * V ∧
    (6 * n - 5) * V ≤ (10 * n - 21) * V ∧
    (10 * n - 21) * V < (10 * n - 13) * V ∧
    (2 * n - 5) * V + 4 < (10 * n - 21) * V := by
  dsimp only
  have hV : 2 * n * (n - 1) ≥ 24 :=
    mul_ge_mul_of_ge (by omega : 2 * n ≥ 8) (by omega : n - 1 ≥ 3) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (2 * n - 1) * (2 * n * (n - 1)) - (2 * n - 5) * (2 * n * (n - 1)) = 4 * (2 * n * (n - 1)) := by grind
    omega
  · have h1 : (4 * n - 12) * (2 * n * (n - 1)) ≥ 4 * 24 :=
      mul_ge_mul_of_ge (by omega : 4 * n - 12 ≥ 4) hV (by omega) (by omega)
    have heq : (6 * n - 17) * (2 * n * (n - 1)) - (2 * n - 5) * (2 * n * (n - 1)) = (4 * n - 12) * (2 * n * (n - 1)) := by grind
    omega
  · have heq : (6 * n - 5) * (2 * n * (n - 1)) - (6 * n - 17) * (2 * n * (n - 1)) = 12 * (2 * n * (n - 1)) := by grind
    omega
  · have h1 : (4 * n - 16) * (2 * n * (n - 1)) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have heq : (10 * n - 21) * (2 * n * (n - 1)) - (6 * n - 5) * (2 * n * (n - 1)) = (4 * n - 16) * (2 * n * (n - 1)) := by grind
    omega
  · have heq : (10 * n - 13) * (2 * n * (n - 1)) - (10 * n - 21) * (2 * n * (n - 1)) = 8 * (2 * n * (n - 1)) := by grind
    omega
  · have h1 : (8 * n - 16) * (2 * n * (n - 1)) ≥ 16 * 24 :=
      mul_ge_mul_of_ge (by omega : 8 * n - 16 ≥ 16) hV (by omega) (by omega)
    have heq : (10 * n - 21) * (2 * n * (n - 1)) - (2 * n - 5) * (2 * n * (n - 1)) = (8 * n - 16) * (2 * n * (n - 1)) := by grind
    omega
