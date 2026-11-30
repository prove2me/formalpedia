-- Prove2me | solution 1 for MetricTSPSublinear.path_cover_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:16:05.908765+00:00
-- url     : https://prove2.me/submissions/76724dd7-5aa5-4dff-b8c6-57e2ee9c2ab9

import Mathlib
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist

open MetricTSPSublinear
open scoped Classical

theorem solution {n : ℕ} (E : Finset (Sym2 (Fin n))) (w : Sym2 (Fin n) → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e) (F : Finset (Fin n × Fin n)) (c : Fin n × Fin n → ℝ)
    (hdom : ∀ f ∈ F, treeDist E w f.1 f.2 ≤ c f)
    (hcov : ∀ e ∈ E, ∃ f ∈ F, e ∈ pathEdges E f.1 f.2) :
    ∑ e ∈ E, w e ≤ ∑ f ∈ F, c f := by
  have hsubE : ∀ f : Fin n × Fin n, pathEdges E f.1 f.2 ⊆ E := fun f => Finset.filter_subset _ _
  calc ∑ e ∈ E, w e ≤ ∑ e ∈ E, ∑ f ∈ F, (if e ∈ pathEdges E f.1 f.2 then w e else 0) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        obtain ⟨f, hf, hef⟩ := hcov e he
        rw [← Finset.sum_erase_add _ _ hf, if_pos hef]
        have : 0 ≤ ∑ g ∈ F.erase f, (if e ∈ pathEdges E g.1 g.2 then w e else 0) :=
          Finset.sum_nonneg (fun g _ => by split_ifs <;> simp [hw e he])
        linarith
    _ = ∑ f ∈ F, ∑ e ∈ E, (if e ∈ pathEdges E f.1 f.2 then w e else 0) := Finset.sum_comm
    _ = ∑ f ∈ F, treeDist E w f.1 f.2 := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [← Finset.sum_filter]
        unfold treeDist
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsubE f h, h⟩⟩
    _ ≤ ∑ f ∈ F, c f := Finset.sum_le_sum hdom
