-- Prove2me | solution 1 for MixedPB.greedy_cc_score_eq_represented_gain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:44:32.547581+00:00
-- url     : https://prove2.me/submissions/e34949eb-e1c3-4770-83dd-1564c9a54e26

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P' : Finset P) (p : P) :
    (Finset.univ.filter fun i => (I.approvals i ∩ insert p P').Nonempty).card =
      (Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty).card +
        ((supporters I p).filter fun i => I.approvals i ∩ P' = ∅).card := by
  classical
  have hset : (Finset.univ.filter fun i => (I.approvals i ∩ insert p P').Nonempty) =
      (Finset.univ.filter fun i => (I.approvals i ∩ P').Nonempty) ∪
        ((supporters I p).filter fun i => I.approvals i ∩ P' = ∅) := by
    ext i
    simp only [supporters, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hq
      by_cases h : (I.approvals i ∩ P').Nonempty
      · exact Or.inl h
      · right
        refine ⟨?_, Finset.not_nonempty_iff_eq_empty.mp h⟩
        rcases hq with ⟨hqa, rfl | hqP⟩
        · exact hqa
        · exact absurd ⟨q, Finset.mem_inter.mpr ⟨hqa, hqP⟩⟩ h
    · rintro (⟨q, hq⟩ | ⟨hp, _⟩)
      · rw [Finset.mem_inter] at hq
        exact ⟨q, Finset.mem_inter.mpr ⟨hq.1, Finset.mem_insert_of_mem hq.2⟩⟩
      · exact ⟨p, Finset.mem_inter.mpr ⟨hp, Finset.mem_insert_self _ _⟩⟩
  rw [hset, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  rw [hi'.2] at hi
  exact Finset.not_nonempty_empty hi
