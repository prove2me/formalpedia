-- Prove2me | solution 21 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T12:34:39.736485+00:00
-- url     : https://prove2.me/submissions/58638038-291d-41eb-b96d-8bcf1f8be5fe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ca.hex_1d.Thm_GRH_power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows
import Theorems.hex_18.hex_2a.Thm_GRH_subexponential_centered_moebius_square_order_bounds_on_disjoint_windows
import Definitions.hex_99.hex_35.Def_GRH_MoebiusBilinear

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by 
  exact (GRH.power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows (GRH.centeredMoebiusBilinear q a)).2
    (GRH.subexponential_centered_moebius_square_order_bounds_on_disjoint_windows q a ha) σ hhalf hone
