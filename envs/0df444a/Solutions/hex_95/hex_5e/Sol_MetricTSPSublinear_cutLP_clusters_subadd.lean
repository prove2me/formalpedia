-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_clusters_subadd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:13.351554+00:00
-- url     : https://prove2.me/submissions/dfba1100-712c-4dca-89d9-c0159f72c505

import Theorems.hex_be.hex_16.Thm_MetricTSPSublinear_cutLP_union_le

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (g : Fin n → ℕ) (h : ℕ → Fin n)
    (hh : ∀ l ∈ S.image g, h l ∈ S ∧ g (h l) = l) (l0 : ℕ) (hl0 : l0 ∈ S.image g) :
    cutLP d S ≤ ∑ l ∈ S.image g, cutLP d (S.filter (fun v => g v = l)) +
      ∑ l ∈ S.image g, d (h l) (h l0) := by
  classical
  set C : ℕ → Finset (Fin n) := fun l => S.filter (fun v => g v = l) with hC
  have hhC : ∀ l ∈ S.image g, h l ∈ C l := fun l hl =>
    Finset.mem_filter.mpr ⟨(hh l hl).1, (hh l hl).2⟩
  -- induction over the labels other than l0
  have key : ∀ M : Finset ℕ, M ⊆ (S.image g).erase l0 →
      cutLP d (C l0 ∪ M.biUnion C) ≤ cutLP d (C l0) + ∑ l ∈ M, (cutLP d (C l) + d (h l) (h l0)) := by
    intro M
    induction M using Finset.induction_on with
    | empty => intro _; simp
    | @insert l M hlM ih =>
      intro hsub
      have hl : l ∈ S.image g := Finset.mem_of_mem_erase (hsub (Finset.mem_insert_self l M))
      have ih' := ih ((Finset.subset_insert l M).trans hsub)
      have hmem0 : h l0 ∈ C l0 ∪ M.biUnion C := Finset.mem_union_left _ (hhC l0 hl0)
      have hu := cutLP_union_le d hd (C l0 ∪ M.biUnion C) (C l) (h l0) (h l) hmem0 (hhC l hl)
      have heq : C l0 ∪ (insert l M).biUnion C = C l0 ∪ M.biUnion C ∪ C l := by
        rw [Finset.biUnion_insert]
        ext v; simp only [Finset.mem_union]; tauto
      rw [heq, Finset.sum_insert hlM, hd.2.1 (h l) (h l0)]
      linarith
  have hS : C l0 ∪ ((S.image g).erase l0).biUnion C = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, hC, Finset.mem_filter]
    constructor
    · rintro (h1 | ⟨l, _, h1⟩)
      · exact h1.1
      · exact h1.1
    · intro hv
      by_cases hgv : g v = l0
      · exact Or.inl ⟨hv, hgv⟩
      · exact Or.inr ⟨g v, ⟨hgv, Finset.mem_image_of_mem g hv⟩, hv, rfl⟩
  have := key ((S.image g).erase l0) (le_refl _)
  rw [hS] at this
  have hsum1 : ∑ l ∈ S.image g, cutLP d (C l) =
      cutLP d (C l0) + ∑ l ∈ (S.image g).erase l0, cutLP d (C l) :=
    (Finset.add_sum_erase _ _ hl0).symm
  have hsum2 : ∑ l ∈ S.image g, d (h l) (h l0) =
      d (h l0) (h l0) + ∑ l ∈ (S.image g).erase l0, d (h l) (h l0) :=
    (Finset.add_sum_erase _ _ hl0).symm
  rw [(hd.1 _ _).2 rfl, zero_add] at hsum2
  rw [Finset.sum_add_distrib] at this
  show cutLP d S ≤ ∑ l ∈ S.image g, cutLP d (C l) + ∑ l ∈ S.image g, d (h l) (h l0)
  linarith
