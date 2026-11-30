-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_refine_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:34:33.195137+00:00
-- url     : https://prove2.me/submissions/bcded302-eae9-45cb-8954-8fdbb41c4251

import Theorems.hex_85.hex_87.Thm_MetricTSPSublinear_cutLP_mono
import Theorems.hex_be.hex_16.Thm_MetricTSPSublinear_cutLP_union_le

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S N : Finset (Fin n)) (f : Fin n → Fin n) (hf : ∀ v ∈ N, f v ∈ S) :
    cutLP d S ≤ cutLP d (S ∪ N) ∧ cutLP d (S ∪ N) ≤ cutLP d S + ∑ v ∈ N, d v (f v) := by
  classical
  have hsing : ∀ v : Fin n, cutLP d {v} ≤ 0 := by
    intro v
    have hp : pairsIn ({v} : Finset (Fin n)) = ∅ := by
      ext e
      simp only [pairsIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro he
      induction e with
      | _ a b =>
        rw [Finset.mk_mem_sym2_iff] at he
        simp only [Finset.mem_singleton] at he
        rw [Sym2.mk_isDiag_iff, he.1, he.2]
    have hfeas : IsCutFeasible ({v} : Finset (Fin n)) (fun _ => 0) := by
      refine ⟨fun _ => le_refl 0, fun A hA hAne hA' => ?_⟩
      exfalso; exact hA' (Finset.Nonempty.subset_singleton_iff hAne |>.mp hA)
    unfold cutLP
    refine csInf_le_of_le (b := 0) ⟨0, ?_⟩ ⟨fun _ => 0, hfeas, ?_⟩ le_rfl
    · rintro t ⟨x, hx, rfl⟩
      rw [hp, Finset.sum_empty]
    · rw [hp, Finset.sum_empty]
  refine ⟨cutLP_mono d hd S (S ∪ N) Finset.subset_union_left, ?_⟩
  induction N using Finset.induction_on with
  | empty => simp
  | @insert v N hv ih =>
    have ih' := ih (fun w hw => hf w (Finset.mem_insert_of_mem hw))
    have hfv : f v ∈ S ∪ N := Finset.mem_union_left _ (hf v (Finset.mem_insert_self v N))
    have hu := cutLP_union_le d hd (S ∪ N) {v} (f v) v hfv (Finset.mem_singleton_self v)
    have heq : S ∪ insert v N = S ∪ N ∪ {v} := by
      ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq, Finset.sum_insert hv, hd.2.1 v (f v)]
    linarith [hsing v]
