-- Prove2me | solution 1 for FactorialHypergraph.geom_range_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:02:42.705157+00:00
-- url     : https://prove2.me/submissions/d0b31b7a-180e-4ac9-a1f2-df703024ac1f

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [geom_sum_eq (by linarith : r ≠ 1)]
  have heq : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [heq, div_le_div_iff_of_pos_right hpos]
  nlinarith [pow_nonneg hr0 n]
end FactorialHypergraph
