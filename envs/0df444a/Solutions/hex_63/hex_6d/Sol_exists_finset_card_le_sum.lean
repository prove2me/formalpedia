-- Prove2me | solution 1 for exists_finset_card_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:26.385489+00:00
-- url     : https://prove2.me/submissions/bf55ac40-635a-49de-a123-29c8389e7984

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ) {m : ℕ}
    (hm : m ≤ ∑ k, N k) : ∃ J : Finset ι, J.card ≤ m ∧ m ≤ ∑ k ∈ J, N k := by
  set P := Finset.univ.filter fun k => N k ≠ 0
  by_cases hP : m ≤ P.card
  · obtain ⟨J, hJP, hJ⟩ := Finset.exists_subset_card_eq hP
    refine ⟨J, hJ.le, ?_⟩
    calc m = ∑ _k ∈ J, 1 := by simp [hJ]
      _ ≤ ∑ k ∈ J, N k := Finset.sum_le_sum fun k hk => by
          have := (Finset.mem_filter.1 (hJP hk)).2; omega
  · refine ⟨P, (not_le.1 hP).le, ?_⟩
    rw [Finset.sum_filter_ne_zero]; exact hm
