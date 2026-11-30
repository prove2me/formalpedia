-- Prove2me | solution 1 for GRH.centered_moebius_cancellation_at_one_square_in_each_dyadic_block
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:47:37.555899+00:00
-- url     : https://prove2.me/submissions/445758fd-5953-44da-ab96-466cbbd3e157
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_89.hex_6f.Def_GRH_OneSidedMoebius
import Theorems.hex_db.hex_ca.Thm_GRH_fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests
import Theorems.hex_70.hex_41.Thm_GRH_finite_dyadic_binomial_moebius_power_bound_in_a_reduced_class
import Theorems.hex_5c.hex_b8.Thm_GRH_centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1/2:ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j b : ℕ,
      let A : ℕ := 2^j
      let D : ℕ := min A (q * ⌊(A:ℝ)^(2*σ-1)⌋₊)
      A+b*D < 2*A → ∃ v : ℕ, A+b*D ≤ v ∧ v < min (2*A) (A+(b+1)*D) ∧
        |GRH.OneSidedMoebius.residue a (v^2) + ((v:ℝ)*GRH.reducedMoebiusHarmonic q v)^2/q| ≤
          C*((v:ℝ)^2+1)^σ := by 
  apply (GRH.centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block q a σ hhalf.le hone.le).mp
  exact ((GRH.fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests.1 q).1.mpr
    (fun θ hl hr b hb => GRH.finite_dyadic_binomial_moebius_power_bound_in_a_reduced_class q b hb θ hl hr)) a ha σ hhalf hone
