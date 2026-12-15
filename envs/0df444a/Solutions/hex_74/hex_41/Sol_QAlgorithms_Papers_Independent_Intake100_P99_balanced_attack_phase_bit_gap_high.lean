-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.balanced_attack_phase_bit_gap_high
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:39:01.740394+00:00
-- url     : https://prove2.me/submissions/5b7134f4-97d3-413a-bec7-1906ebdc2b05

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_0a.hex_21.Thm_QAlgorithms_Papers_Independent_Intake100_P99_balanced_attack_phase_bit_gap

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2) (hhigh : 1 / 4 < delta)
    (rho : (n : ℕ) → Matrix (PairCoinBits n) (PairCoinBits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hbalanced : ExponentiallySmall
      (fun n => coinXFailure (traceLeft (rho n)) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => phaseBitGapFailure (rho n) delta epsilon) :=
  balanced_attack_phase_bit_gap delta hdelta rho hstate hbalanced

end
