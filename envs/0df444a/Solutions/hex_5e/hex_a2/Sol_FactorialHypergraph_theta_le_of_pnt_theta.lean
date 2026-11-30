-- Prove2me | solution 1 for FactorialHypergraph.theta_le_of_pnt_theta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:59.038097+00:00
-- url     : https://prove2.me/submissions/e882138c-3c91-4f60-8650-079ee74ce489

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (h : Tendsto (fun x : ℝ => θ x / x) atTop (nhds 1)) :
    ∀ᶠ x : ℝ in atTop, θ x ≤ 1.01 * x := by
  have hlt : ∀ᶠ x : ℝ in atTop, θ x / x < 1.01 :=
    h.eventually_lt_const (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlt] with x hx hxlt
  rw [div_lt_iff₀ hx] at hxlt
  nlinarith
end FactorialHypergraph
