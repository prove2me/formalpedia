-- Prove2me | solution 1 for MetricTSPSublinear.mst_diam_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:45.684241+00:00
-- url     : https://prove2.me/submissions/0ea6aedd-9ac2-49a1-9b24-76f3df6cf064

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2
import Theorems.hex_6a.hex_ae.Thm_MetricTSPSublinear_cutLP_pair_diam
import Theorems.hex_bb.hex_ab.Thm_MetricTSPSublinear_opt_attained

open MetricTSPSublinear CombOpt.SpanningTree in
theorem solution {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ u v : Fin n, d u v ≤ DoublingMST.mstWeight d) ∧
    ∀ D : ℝ, (∀ u v : Fin n, d u v ≤ D) → DoublingMST.mstWeight d ≤ ((n : ℝ) - 1) * D := by
  refine ⟨fun u v => ?_, fun D hD => ?_⟩
  · have h1 := (claim_3_2 d hd).2
    have h2 := (cutLP_pair_diam d hd).2 Finset.univ u (Finset.mem_univ _) v (Finset.mem_univ _)
    linarith
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨-, T, hT, hw⟩ := opt_attained hn d
    have hcard := (isSpanningTree_iff_card _ T hT.1).mp hT
    rw [Fintype.card_fin] at hcard
    have hcardR : (T.card : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hcard
    have hle : ∀ e, DoublingMST.edgeCost d e ≤ D := by
      intro e
      induction e with
      | _ x y => exact (min_le_left _ _).trans (hD x y)
    have hsum : DoublingMST.treeWeight d T ≤ ∑ _e ∈ T, D := by
      unfold DoublingMST.treeWeight
      exact Finset.sum_le_sum (fun e _ => hle e)
    rw [Finset.sum_const, nsmul_eq_mul, hcardR, hw] at hsum
    exact hsum
