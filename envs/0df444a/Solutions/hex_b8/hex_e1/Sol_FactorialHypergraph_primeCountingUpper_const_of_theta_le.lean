-- Prove2me | solution 1 for FactorialHypergraph.primeCountingUpper_const_of_theta_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:19:10.444974+00:00
-- url     : https://prove2.me/submissions/e2d8d5c2-575f-4160-841f-fd3b320fa719

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_79.hex_f1.Thm_FactorialHypergraph_card_primesLE_eq_primeCounting
import Theorems.hex_10.hex_78.Thm_P2M_FactorialHypergraph_eventually_primeCounting_le_of_theta_le__57b897c5445d

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution {b c : ℝ} (hc : c < b)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ b * (y : ℝ) / Real.log y := by
  obtain ⟨X, hX⟩ := (eventually_primeCounting_le_of_theta_le' hc hθ).exists_forall_of_atTop
  refine ⟨⌈X⌉₊, fun y hy => ?_⟩
  have hXy : X ≤ (y : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast hy)
  have hy' := hX (y : ℝ) hXy
  rw [Nat.floor_natCast] at hy'
  rwa [card_primesLE_eq_primeCounting]
end FactorialHypergraph
