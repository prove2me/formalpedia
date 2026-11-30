-- Prove2me | solution 1 for FactorialHypergraph.term_le_loglog_diff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:09:32.658177+00:00
-- url     : https://prove2.me/submissions/515b3170-dc86-4efb-98e3-483fcb2ac326

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_8c.hex_36.Thm_FactorialHypergraph_log_pos_of_two_le
import Theorems.hex_8c.hex_c2.Thm_FactorialHypergraph_log_sub_log_bounds

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    Real.log n * (invLog n - invLog (n + 1))
      ≤ Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n) := by
  have ha : 0 < Real.log n := log_pos_of_two_le hn
  have hab : Real.log n ≤ Real.log (n + 1 : ℕ) := by
    apply Real.log_le_log (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
    exact_mod_cast Nat.le_succ n
  have hb : 0 < Real.log (n + 1 : ℕ) := lt_of_lt_of_le ha hab
  have hid : Real.log n * (invLog n - invLog (n + 1))
      = (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) := by
    rw [invLog, invLog]
    field_simp
  rw [hid]
  exact (log_sub_log_bounds ha hab).1
end FactorialHypergraph
