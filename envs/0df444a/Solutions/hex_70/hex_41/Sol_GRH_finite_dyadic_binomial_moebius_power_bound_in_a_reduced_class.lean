-- Prove2me | solution 1 for GRH.finite_dyadic_binomial_moebius_power_bound_in_a_reduced_class
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:22:30.453518+00:00
-- url     : https://prove2.me/submissions/e711d183-917b-4322-b493-01fdbca47c1d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
import Theorems.hex_3b.hex_31.Thm_GRH_fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations
import Theorems.hex_d4.hex_64.Thm_GRH_cofinal_factorial_upper_bound_for_long_shift_moebius_correlations

open Finset GRH.BinomialMoebius

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1/2:ℝ)<σ) (hone : σ<1) : classTests a σ := by 
  have g := GRH.fixed_modulus_moebius_cancellation_iff_one_sided_long_shift_correlations
  have all := g.2.2.mpr GRH.cofinal_factorial_upper_bound_for_long_shift_moebius_correlations
  exact ((g.1 q).2 σ hhalf).2.1 ((g.1 q).1.mp (all q) σ hhalf hone) a ha
