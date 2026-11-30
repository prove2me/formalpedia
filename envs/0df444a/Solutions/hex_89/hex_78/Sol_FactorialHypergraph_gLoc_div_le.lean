-- Prove2me | solution 1 for FactorialHypergraph.gLoc_div_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:16:55.319721+00:00
-- url     : https://prove2.me/submissions/365352c0-2663-46f2-8508-51ea552a9da1

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hchi : p % 5 = 1 ∨ p % 5 = 4) :
    gLoc p / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) + 9 / (p : ℝ) ^ 2 := by
  have h11 : (11 : ℕ) ≤ p := eleven_le_of_chi5_eq_one hp ((chi5_eq_one_iff p).mpr hchi)
  have hR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
  unfold gLoc
  rw [if_pos hchi, div_div, div_le_iff₀ (by nlinarith)]
  have e : (2 : ℝ) / (p : ℝ) + 9 / (p : ℝ) ^ 2 = (2 * (p : ℝ) + 9) / (p : ℝ) ^ 2 := by field_simp
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((p : ℝ) - 11)]
end FactorialHypergraph
