-- Prove2me | solution 1 for BatchMaxService.Metric.primTree_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:13.727146+00:00
-- url     : https://prove2.me/submissions/66e3f8e1-9384-4dae-89a9-6a3da78cc233

import Theorems.hex_71.hex_c0.Thm_BatchMaxService_Metric_primTree_isTree
import Theorems.hex_4f.hex_bc.Thm_BatchMaxService_Metric_primTree_weight_le_walk
import Theorems.hex_80.hex_02.Thm_BatchMaxService_Metric_openTraversal_spec

open BatchMaxService.Metric

theorem solution {n : ℕ} [MetricSpace (Fin n)] :
    TreeApproximation 2 (primTree (n := n)) := by
  classical
  intro A hA
  obtain ⟨htree, hv⟩ := primTree_isTree A hA
  refine ⟨htree, by rw [hv], ?_⟩
  obtain ⟨a, ha⟩ := hA
  have key : ∀ F : MetricTree n, IsTree F → A ⊆ F.vertices →
      treeWeight (primTree A).1 ≤ 2 * treeWeight F := by
    intro F hF hAF
    obtain ⟨-, -, hcov, -, hlen⟩ := openTraversal_spec F hF a a (hAF ha) (hAF ha)
    exact le_trans (primTree_weight_le_walk A ⟨a, ha⟩ _ (fun x hx => hcov x (hAF hx))) hlen
  unfold SteinerCost
  set S := (treeCandidates n).filter fun F => IsTree F ∧ A ⊆ F.vertices
  by_cases hne : S.Nonempty
  · obtain ⟨F, hF, hFeq⟩ := Finset.exists_mem_eq_inf S hne (fun F => ENNReal.ofReal (treeWeight F))
    rw [hFeq]
    have hF' := (Finset.mem_filter.1 hF).2
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (key F hF'.1 hF'.2)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.inf_empty]
    simp
