-- Prove2me | solution 1 for PvsNP.sparse_kernel_of_choose_gt
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:45:36.183016+00:00
-- url     : https://prove2.me/submissions/66ba563d-58a2-4ebe-8c15-77e2fe126462

import Mathlib

set_option autoImplicit false

open scoped symmDiff

namespace SparseCheckpointKernelSubmission

/-- A linear digest with fewer outputs than a weight sphere has a
nonzero kernel element supported on at most twice that weight. -/
theorem sparse_kernel_of_choose_gt {I Tag : Type} [DecidableEq I] [Fintype Tag]
    [AddCommGroup Tag] (positions : Finset I) (radius : ℕ) (digest : Finset I → Tag)
    (linear : ∀ a b, digest (a ∆ b) = digest a - digest b)
    (large : Fintype.card Tag < positions.card.choose radius) :
    ∃ pattern : Finset I, pattern.Nonempty ∧ pattern ⊆ positions ∧
      pattern.card ≤ 2 * radius ∧ digest pattern = 0 := by
  classical
  have crowd : (Finset.univ : Finset Tag).card < (positions.powersetCard radius).card := by
    simpa using large
  obtain ⟨a, ain, b, bin, different, same⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to crowd
      (f := digest) (fun _ _ => Finset.mem_univ _)
  obtain ⟨aSub, aSize⟩ := Finset.mem_powersetCard.mp ain
  obtain ⟨bSub, bSize⟩ := Finset.mem_powersetCard.mp bin
  refine ⟨a ∆ b, Finset.symmDiff_nonempty.mpr different,
    Finset.symmDiff_subset_union.trans (Finset.union_subset aSub bSub), ?_, ?_⟩
  · calc
      _ ≤ (a ∪ b).card := Finset.card_le_card Finset.symmDiff_subset_union
      _ ≤ a.card + b.card := Finset.card_union_le _ _
      _ = _ := by omega
  · rw [linear, same, sub_self]

end SparseCheckpointKernelSubmission

theorem solution {I Tag : Type} [DecidableEq I] [Fintype Tag]
    [AddCommGroup Tag] (positions : Finset I) (radius : ℕ) (digest : Finset I → Tag)
    (linear : ∀ a b, digest (a ∆ b) = digest a - digest b)
    (large : Fintype.card Tag < positions.card.choose radius) :
    ∃ pattern : Finset I, pattern.Nonempty ∧ pattern ⊆ positions ∧
      pattern.card ≤ 2 * radius ∧ digest pattern = 0 := by
  exact SparseCheckpointKernelSubmission.sparse_kernel_of_choose_gt positions radius digest linear large

#print axioms solution
