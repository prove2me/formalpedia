-- Prove2me | solution 22 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T14:29:55.061155+00:00
-- url     : https://prove2.me/submissions/9b9cf652-1ed3-4fae-8e24-0717606cab09
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5c.hex_b8.Thm_GRH_centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block
import Theorems.hex_8f.hex_1e.Thm_GRH_centered_moebius_cancellation_at_one_square_in_each_dyadic_block

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by
  exact (GRH.centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block q a σ hhalf.le hone.le).2
    (GRH.centered_moebius_cancellation_at_one_square_in_each_dyadic_block q a ha σ hhalf hone)
