-- Prove2me | solution 1 for N4Code.colVal_unique_of_count_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:37:27.947427+00:00
-- url     : https://prove2.me/submissions/e866e1e3-b7cd-43ee-8c6b-f0892a0dbd4e

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} {i : ℕ} (t0 : Fin n)
    (ht0 : colVal (C t0) = i) (h1 : count C i = 1) :
    ∀ u : Fin n, colVal (C u) = i → u = t0 := by
  intro u hu
  by_contra hne
  have hu' : u ∈ (Finset.univ.filter fun v : Fin n => colVal (C v) = i) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ u, hu⟩
  have ht0' : t0 ∈ (Finset.univ.filter fun v : Fin n => colVal (C v) = i) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ t0, ht0⟩
  have hsub : ({u, t0} : Finset (Fin n)) ⊆
      (Finset.univ.filter fun v : Fin n => colVal (C v) = i) := by
    intro v hv
    simp at hv
    rcases hv with hv | hv
    · subst v; exact hu'
    · subst v; exact ht0'
  have hcard2 : 2 ≤ ({u, t0} : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem]
    · simp
    · intro hmem
      exact hne (by simpa using hmem)
  have hc : 2 ≤ count C i := by
    simpa [count_eq_card] using le_trans hcard2 (Finset.card_le_card hsub)
  omega
end N4Code
