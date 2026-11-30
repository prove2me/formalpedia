-- Prove2me | solution 1 for NUS.sum_card_loseSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:48:32.496674+00:00
-- url     : https://prove2.me/submissions/9b1b882c-745f-4bcd-9ceb-af317372aea9

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_e5.hex_58.Thm_NUS_mem_coveredSet
import Theorems.hex_54.hex_9f.Thm_NUS_eq_of_mem_loseSet

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution (R : Finset (Configuration V)) (σ ω : V → Bool) :
    ∑ u : V, (loseSet R σ ω u).card ≤ (coveredSet R σ ω).card := by
  have hdisj : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint (loseSet R σ ω) := by
    intro u _ u' _ hne
    refine Finset.disjoint_left.mpr fun v hv hv' => hne ?_
    obtain ⟨hoff, w, hw, hww⟩ := mem_coveredSet.mp (Finset.mem_sdiff.mp hv).1
    exact (eq_of_mem_loseSet hv hw hww).symm.trans (eq_of_mem_loseSet hv' hw hww)
  calc ∑ u : V, (loseSet R σ ω u).card
      = (Finset.univ.biUnion (loseSet R σ ω)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (coveredSet R σ ω).card := Finset.card_le_card (by
        intro v hv
        obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_sdiff.mp hvu).1)
end NUS
