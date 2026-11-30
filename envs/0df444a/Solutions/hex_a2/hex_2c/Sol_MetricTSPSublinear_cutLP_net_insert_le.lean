-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_net_insert_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:34:11.784135+00:00
-- url     : https://prove2.me/submissions/2a2434ec-8689-4ded-864d-1fa05ccc49f4

import Theorems.hex_be.hex_16.Thm_MetricTSPSublinear_cutLP_union_le

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (N S : Finset (Fin n)) (hNS : N ⊆ S) (r : Fin n → Fin n) (hr : ∀ v ∈ S \ N, r v ∈ N) :
    cutLP d S ≤ cutLP d N + ∑ v ∈ S \ N, d v (r v) := by
  classical
  have hsing : ∀ a : Fin n, cutLP d {a} = 0 := by
    intro a
    have hp : pairsIn ({a} : Finset (Fin n)) = ∅ := by
      ext e
      induction e with
      | _ u v =>
        simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_singleton,
          Sym2.mk_isDiag_iff, Finset.notMem_empty, iff_false, not_and, not_not]
        rintro ⟨rfl, rfl⟩; rfl
    unfold cutLP
    have hset : {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible {a} x ∧
        t = ∑ e ∈ pairsIn {a}, DoublingMST.edgeCost d e * x e} = {0} := by
      ext t
      simp only [hp, Finset.sum_empty, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩; rfl
      · rintro rfl
        refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun A hA hAne hAS => ?_⟩, rfl⟩
        exfalso
        apply hAS
        obtain ⟨b, hb⟩ := hAne
        have hba : b = a := Finset.mem_singleton.mp (hA hb)
        subst hba
        exact Finset.Subset.antisymm hA (Finset.singleton_subset_iff.mpr hb)
    rw [hset, csInf_singleton]
  have key : ∀ A : Finset (Fin n), A ⊆ S \ N →
      cutLP d (N ∪ A) ≤ cutLP d N + ∑ v ∈ A, d v (r v) := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simp
    | insert a A ha ih =>
      intro hA
      have hA' : A ⊆ S \ N := (Finset.subset_insert a A).trans hA
      have haS : a ∈ S \ N := hA (Finset.mem_insert_self a A)
      have hra : r a ∈ N ∪ A := Finset.mem_union_left _ (hr a haS)
      have hu := cutLP_union_le d hd (N ∪ A) {a} (r a) a hra (Finset.mem_singleton_self a)
      rw [hsing, add_zero] at hu
      have heq : N ∪ insert a A = (N ∪ A) ∪ {a} := by
        ext x; simp [or_comm, or_left_comm]
      rw [heq, Finset.sum_insert ha]
      have := ih hA'
      have hs := hd.2.1 (r a) a
      linarith
  have := key (S \ N) le_rfl
  rwa [Finset.union_sdiff_of_subset hNS] at this
