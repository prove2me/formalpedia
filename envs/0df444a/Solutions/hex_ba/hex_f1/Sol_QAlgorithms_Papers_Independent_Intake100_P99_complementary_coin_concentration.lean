-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.complementary_coin_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:18:25.783359+00:00
-- url     : https://prove2.me/submissions/e59a4134-f9fc-4968-ad3d-8a26343e5dc2

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_16.hex_ec.Thm_QAlgorithms_Papers_Independent_Intake100_P99_complementary_coin_concentration_low
import Theorems.hex_40.hex_53.Thm_QAlgorithms_Papers_Independent_Intake100_P99_complementary_coin_concentration_high

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99
open QAlgorithms.Papers.Independent.Information100.P69 (diamond)
open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

theorem solution
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2)
    (rho : (n : ℕ) → Matrix (Qubits n) (Qubits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hX : ExponentiallySmall (fun n => coinXFailure (rho n) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => coinZFailure (rho n) delta epsilon) := by
  by_cases hlow : delta ≤ 1 / 4
  · exact QAlgorithms.Papers.Independent.Intake100.P99.complementary_coin_concentration_low
      delta hdelta hlow rho hstate hX
  · have hhigh : 1 / 4 < delta := lt_of_not_ge hlow
    exact QAlgorithms.Papers.Independent.Intake100.P99.complementary_coin_concentration_high
      delta hdelta hhigh rho hstate hX

end
