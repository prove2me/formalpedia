-- Prove2me | solution 23 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:47:35.967808+00:00
-- url     : https://prove2.me/submissions/7908821d-5bf5-4f55-be0c-78ce34603ee3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_99.hex_35.Def_GRH_MoebiusBilinear
import Theorems.hex_db.hex_ca.Thm_GRH_fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests
import Theorems.hex_70.hex_41.Thm_GRH_finite_dyadic_binomial_moebius_power_bound_in_a_reduced_class

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by 
  exact ((GRH.fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests.1 q).1.mpr
    (fun θ hl hr b hb => GRH.finite_dyadic_binomial_moebius_power_bound_in_a_reduced_class q b hb θ hl hr)) a ha σ hhalf hone
