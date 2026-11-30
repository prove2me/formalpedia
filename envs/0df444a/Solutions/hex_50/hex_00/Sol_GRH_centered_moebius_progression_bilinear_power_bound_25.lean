-- Prove2me | solution 25 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:48:39.723916+00:00
-- url     : https://prove2.me/submissions/3cc6121e-99dd-4186-8a55-d85e3851e7d4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_99.hex_35.Def_GRH_MoebiusBilinear
import Theorems.hex_98.hex_b0.Thm_GRH_centered_moebius_iff_cofinal_factorial_square_tests
import Theorems.hex_75.hex_66.Thm_GRH_square_root_error_for_balanced_moebius_progression_sums
import Theorems.hex_25.hex_97.Thm_GRH_cofinal_balanced_moebius_prime_window_power_bound

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by
  have squares := GRH.square_root_error_for_balanced_moebius_progression_sums.2.2.2.mpr
    GRH.cofinal_balanced_moebius_prime_window_power_bound
  exact (GRH.centered_moebius_iff_cofinal_factorial_square_tests.1.mpr squares) q a ha σ hhalf hone
