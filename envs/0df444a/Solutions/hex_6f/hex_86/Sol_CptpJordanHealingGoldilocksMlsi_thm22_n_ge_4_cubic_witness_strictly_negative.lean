-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm22_n_ge_4_cubic_witness_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:05:21.35102+00:00
-- url     : https://prove2.me/submissions/3fbc7dc2-5d93-4c75-b163-b8b023e301a1

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (M : Int) :
    ((M = 2) → M * M * M * (M - 2) = 0) ∧
    ((M ≥ 3) → M * M * M * (M - 2) ≥ 27) := by
  constructor
  · intro h; subst h; decide
  · intro h
    have hM2 : M * M ≥ 9 := by
      have hpos : (M - 3) * (M + 3) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      grind
    have hM3 : M * M * M ≥ 27 := by
      have h1 : M * M * M ≥ 9 * M := Int.mul_le_mul_of_nonneg_right hM2 (by omega)
      omega
    have hfin : M * M * M * (M - 2) ≥ 27 * 1 :=
      Int.mul_le_mul hM3 (by omega) (by omega) (by omega)
    omega
