-- Prove2me | solution 2 for FactorialHypergraph.rootCount_five_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:01:52.68433+00:00
-- url     : https://prove2.me/submissions/a1ebd464-9d4c-4487-b055-3bed7428f917

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem not25_aux (i : ℕ) : ¬ (25 ∣ fq i) := by
  intro h
  unfold fq at h
  have h1 : (i ^ 2 + 3 * i + 1) % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have h2 : (i ^ 2 + 3 * i + 1) % 25 = ((i % 25) ^ 2 + 3 * (i % 25) + 1) % 25 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have h3 : i % 25 < 25 := Nat.mod_lt _ (by norm_num)
  rw [h2] at h1
  interval_cases (i % 25) <;> simp_all

theorem solution {e : ℕ} (he : 2 ≤ e) : rootCount (5 ^ e) = 0 := by
  unfold rootCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ h
  apply not25_aux a
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  exact (show 25 ∣ 5 ^ (f + 2) from ⟨5 ^ f, by ring⟩).trans h

