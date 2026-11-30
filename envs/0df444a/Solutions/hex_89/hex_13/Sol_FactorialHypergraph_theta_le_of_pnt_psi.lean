-- Prove2me | solution 1 for FactorialHypergraph.theta_le_of_pnt_psi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:10:43.579271+00:00
-- url     : https://prove2.me/submissions/1c71914b-5145-403b-b086-ac06b93fc7ca

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (h : Tendsto (fun x : ℝ => ψ x / x) atTop (nhds 1)) :
    ∀ᶠ x : ℝ in atTop, θ x ≤ 1.01 * x := by
  have hlt : ∀ᶠ x : ℝ in atTop, ψ x / x < 1.01 :=
    h.eventually_lt_const (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlt] with x hx hxlt
  rw [div_lt_iff₀ hx] at hxlt
  nlinarith [Chebyshev.theta_le_psi x]
end FactorialHypergraph
