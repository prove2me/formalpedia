-- Prove2me | solution 1 for FactorialHypergraph.two_mul_cube_le_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:11:45.020113+00:00
-- url     : https://prove2.me/submissions/2286b1d3-f200-4406-bb62-7531a5a8ee39

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L : ℕ} (hL : 8 ≤ L) : 2 * L ^ 3 ≤ L.factorial := by
  induction L with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 8 with hn | hn
    · have hn7 : n = 7 := by omega
      subst hn7
      norm_num [Nat.factorial]
    · have h := ih (by omega)
      rw [Nat.factorial_succ]
      have hkey : (n + 1) ^ 2 ≤ n ^ 3 := by nlinarith
      have hcube : 2 * (n + 1) ^ 3 ≤ (n + 1) * (2 * n ^ 3) := by nlinarith
      exact le_trans hcube (Nat.mul_le_mul_left _ h)
end FactorialHypergraph
