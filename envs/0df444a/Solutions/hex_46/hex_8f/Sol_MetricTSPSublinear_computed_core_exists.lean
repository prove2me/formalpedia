-- Prove2me | solution 1 for MetricTSPSublinear.computed_core_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:16:14.2331+00:00
-- url     : https://prove2.me/submissions/a253a8dc-8eaf-4cfd-a909-ac7e605681c6

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_53.hex_a2.Def_MetricTSPSublinear_Dominated
import Definitions.hex_5e.hex_ef.Def_MetricTSPSublinear_dualOf
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible
import Theorems.hex_9f.hex_7b.Thm_MetricTSPSublinear_claim_4_1
import Theorems.hex_64.hex_03.Thm_MetricTSPSublinear_lemma_4_2
import Theorems.hex_31.hex_0f.Thm_MetricTSPSublinear_cutLP_weak_duality
import Theorems.hex_5a.hex_45.Thm_MetricTSPSublinear_cutLP_strong_duality

open MetricTSPSublinear
open scoped Classical

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (∃ C : SteinerTree S, Dominated d C ∧ C.weight = cutLP d S) ∧
      ∀ F : SteinerTree S, Dominated d F → F.weight ≤ cutLP d S := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hval⟩ := cutLP_strong_duality d hd S
    obtain ⟨C, hC, hw⟩ := lemma_4_2 d hd S hS y hy
    exact ⟨C, hC, hw.trans hval⟩
  · intro F hF
    obtain ⟨x₀, hx₀⟩ := hS
    have hfeas := (claim_4_1 d hd S F x₀ hx₀).mpr hF
    have hsum : ∑ A, dualOf F x₀ A = F.weight := by
      unfold dualOf SteinerTree.weight
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.sum_ite_eq]
      simp
    rw [← hsum]
    exact cutLP_weak_duality d hd S _ hfeas
