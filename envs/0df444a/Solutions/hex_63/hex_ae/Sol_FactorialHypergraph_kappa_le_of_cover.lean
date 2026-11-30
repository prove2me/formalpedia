-- Prove2me | solution 1 for FactorialHypergraph.kappa_le_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:28:13.948061+00:00
-- url     : https://prove2.me/submissions/adc06aac-0694-4d68-8591-3198adce61a8

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_5f.hex_a1.Thm_FactorialHypergraph_RainbowCover_log_modulus_eq_weight

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (C : RainbowCover L) : kappa L ≤ Real.log (C.modulus : ℝ) := by
  rw [C.log_modulus_eq_weight]
  refine csInf_le ⟨0, ?_⟩ ⟨C, rfl⟩
  rintro w ⟨C', rfl⟩
  exact Finset.sum_nonneg fun q hq =>
    Real.log_nonneg (by exact_mod_cast (C'.prime_mem q hq).one_lt.le)
end FactorialHypergraph
