-- Prove2me | solution 1 for FactorialHypergraph.sum_Ioc_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:56:10.229073+00:00
-- url     : https://prove2.me/submissions/3da0cb1c-85e9-49a5-8c2b-54f181ae523e

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (c f : ℕ → ℝ) (M : ℕ) {N : ℕ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, c n * f n
      = (∑ n ∈ Finset.Ioc M N, c n) * f N
        + ∑ n ∈ Finset.Ico (M + 1) N, (∑ k ∈ Finset.Ioc M n, c k) * (f n - f (n + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ih]
    rcases eq_or_lt_of_le hMN with h | h
    · subst h; simp
    · rw [Finset.sum_Ico_succ_top (by omega)]; ring
end FactorialHypergraph
