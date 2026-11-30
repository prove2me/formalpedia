-- Prove2me | solution 1 for FactorialHypergraph.card_Tset_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:40:08.329004+00:00
-- url     : https://prove2.me/submissions/a4ab1723-77e2-492d-96f6-007b6bdbd18f

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_5a.hex_35.Thm_FactorialHypergraph_Tset_eq_Ico
import Theorems.hex_6b.hex_5c.Thm_FactorialHypergraph_nat_div_bounds

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (L m a : ℕ) (hm : 0 < m) :
    ((Tset L m a).card : ℝ) ≤ (L : ℝ) / (m : ℝ) + 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Tset_eq_Ico L m a hm, Nat.card_Ico]
  by_cases ha : a ≤ L
  · rw [if_pos ha]
    have hle : ((L - a) / m + 1 - (if a = 0 then 1 else 0) : ℕ) ≤ (L - a) / m + 1 :=
      Nat.sub_le _ _
    have hleR : (((L - a) / m + 1 - (if a = 0 then 1 else 0) : ℕ) : ℝ)
        ≤ (((L - a) / m : ℕ) : ℝ) + 1 := by
      have : (((L - a) / m + 1 - (if a = 0 then 1 else 0) : ℕ) : ℝ)
          ≤ (((L - a) / m + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at this
      linarith
    have hd := (nat_div_bounds (L - a) m hm).1
    have hsub : ((L - a : ℕ) : ℝ) ≤ (L : ℝ) := by
      have : (L - a : ℕ) ≤ L := Nat.sub_le _ _
      exact_mod_cast this
    have hmono : ((L - a : ℕ) : ℝ) / (m : ℝ) ≤ (L : ℝ) / (m : ℝ) := by gcongr
    linarith
  · rw [if_neg ha]
    have h0 : ((0 - (if a = 0 then 1 else 0) : ℕ) : ℝ) = 0 := by
      split_ifs <;> simp
    rw [h0]
    positivity
end FactorialHypergraph
