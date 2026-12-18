-- Prove2me | solution 1 for ProperEqExtensive.T42.epsHat_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:44:22.40346+00:00
-- url     : https://prove2.me/submissions/8acbe083-86be-444a-9bfd-28c778eb4eec

import Mathlib

namespace ProperEqExtensive
namespace EH

theorem eh_main (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) * N ≤ ε ∧
    ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) < 1 / (N : ℝ) ^ 2 ∧
    ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) ≤ 1 / (2 * (N : ℝ) ^ 2 * d) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : ε ^ (N + 1) ≤ ε := by
    calc ε ^ (N + 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by omega)
      _ = ε := pow_one ε
  have hpos : 0 < ε ^ (N + 1) := pow_pos hε0 _
  have hD : 0 < 8 * (N : ℝ) ^ 2 * d := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    have : (N : ℝ) ≤ 8 * (N : ℝ) ^ 2 * d := by nlinarith
    nlinarith
  · rw [div_lt_div_iff₀ hD (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ hD (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]

end EH
end ProperEqExtensive

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) : ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) * N ≤ ε ∧ ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) < 1 / (N : ℝ) ^ 2 ∧ ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) ≤ 1 / (2 * (N : ℝ) ^ 2 * d) :=
  ProperEqExtensive.EH.eh_main ε hε0 hε1 N d hN hd
