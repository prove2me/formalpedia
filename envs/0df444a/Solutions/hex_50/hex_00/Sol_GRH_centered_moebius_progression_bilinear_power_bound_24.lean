-- Prove2me | solution 24 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:22:28.012524+00:00
-- url     : https://prove2.me/submissions/f101de34-3be9-49ac-ab3f-b347ee1e4a11
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_99.hex_35.Def_GRH_MoebiusBilinear
import Theorems.hex_3b.hex_31.Thm_GRH_fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations
import Theorems.hex_d4.hex_64.Thm_GRH_cofinal_factorial_upper_bound_for_long_shift_moebius_correlations

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by 
  exact (GRH.fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations.2.2.mpr
    GRH.cofinal_factorial_upper_bound_for_long_shift_moebius_correlations) q a ha σ hhalf hone
