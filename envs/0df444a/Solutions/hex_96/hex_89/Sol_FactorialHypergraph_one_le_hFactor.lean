-- Prove2me | solution 1 for FactorialHypergraph.one_le_hFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:14:35.632266+00:00
-- url     : https://prove2.me/submissions/7bf9b8a5-3a96-46ef-bd02-87be05465e20

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m : ℕ} : 1 ≤ hFactor m := by
  classical
  have key : ∀ p ∈ m.primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4),
      (1 : ℝ) ≤ (1 - 2 / (p : ℝ))⁻¹ := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have h11 : (11 : ℕ) ≤ p := eleven_le_of_chi5_eq_one hpp ((chi5_eq_one_iff p).mpr hp.2)
    have h11' : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
    have hd : 2 / (p : ℝ) ≤ 2 / 11 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h11'
    have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
    have hle : 1 - 2 / (p : ℝ) ≤ 1 := by
      have : 0 ≤ 2 / (p : ℝ) := by positivity
      linarith
    exact (one_le_inv₀ hpos).mpr hle
  calc (1 : ℝ) = ∏ _p ∈ m.primeFactors with (_p % 5 = 1 ∨ _p % 5 = 4), (1 : ℝ) := by simp
    _ ≤ hFactor m := Finset.prod_le_prod (fun _ _ => zero_le_one) key
end FactorialHypergraph
