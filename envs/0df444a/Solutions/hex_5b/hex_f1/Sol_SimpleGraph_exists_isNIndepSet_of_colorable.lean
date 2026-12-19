-- Prove2me | solution 1 for SimpleGraph.exists_isNIndepSet_of_colorable
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:00.581963+00:00
-- url     : https://prove2.me/submissions/4ddc2805-868b-4ae0-9ca9-1416ead0ac91

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (hcol : G.Colorable k) (hn : k * (n - 1) < Fintype.card V) :
    ∃ S : Finset V, G.IsNIndepSet n S := by
  classical
  cases n with
  | zero => exact ⟨∅, ⟨by simp, Finset.card_empty⟩⟩
  | succ m =>
    obtain ⟨C⟩ := hcol
    have hsum : ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c) = Fintype.card V := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt (by simpa [hsum] using hn :
      ∑ _c : Fin k, m < ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c))
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    exact ⟨S, ⟨fun a ha b hb _ hadj ↦ C.valid hadj
      ((Finset.mem_filter.mp (hSsub ha)).2.trans (Finset.mem_filter.mp (hSsub hb)).2.symm), hScard⟩⟩
