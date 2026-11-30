-- Prove2me | solution 1 for FactorialHypergraph.rootCount_prime_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:01:57.213883+00:00
-- url     : https://prove2.me/submissions/bdf372ea-3513-4870-a960-25c8f0c5c48c

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_3b.hex_d9.Thm_FactorialHypergraph_rootCount_prime_pow_le
import Theorems.hex_ea.hex_09.Thm_FactorialHypergraph_rootCount_eq_one_add_chi5


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hchi : chi5 p ≠ 1) (he : 1 ≤ e) : rootCount (p ^ e) = 0 := by
  have hzero : rootCount p = 0 := by
    have h := rootCount_eq_one_add_chi5 hp
    have h5 : p % 5 ≠ 0 := by
      intro hcon
      exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero hcon)).symm
    have : chi5 p = -1 := by
      unfold chi5 at hchi ⊢
      have : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
      interval_cases h : (p % 5) <;> simp_all
    rw [this] at h
    have : (rootCount p : ℝ) = 0 := by linarith
    exact_mod_cast this
  have := rootCount_prime_pow_le hp hp5 he
  omega
end FactorialHypergraph
