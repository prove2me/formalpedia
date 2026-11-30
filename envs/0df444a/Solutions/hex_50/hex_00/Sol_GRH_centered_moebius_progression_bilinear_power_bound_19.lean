-- Prove2me | solution 19 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T08:16:13.708137+00:00
-- url     : https://prove2.me/submissions/584e6b6d-1924-42da-8a62-305329d3bdf8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ab.hex_31.Thm_GRH_centered_power_bound_iff_summability_of_its_logarithmic_moments
import Theorems.hex_f4.hex_d6.Thm_GRH_all_logarithmic_orders_for_centered_bilinear_and_rational_sums
import Theorems.hex_dc.hex_07.Thm_GRH_centered_moebius_log_moment_series_converges_below_one_half

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by
  refine (GRH.centered_power_bound_iff_summability_of_its_logarithmic_moments).2 ?_ q a ha σ hhalf hone
  intro r _ b hb
  exact ⟨GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums.2.2 r b, GRH.centered_moebius_log_moment_series_converges_below_one_half r b hb⟩
