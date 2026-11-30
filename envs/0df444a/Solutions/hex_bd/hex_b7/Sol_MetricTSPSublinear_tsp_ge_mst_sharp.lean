-- Prove2me | solution 1 for MetricTSPSublinear.tsp_ge_mst_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:57:49.267224+00:00
-- url     : https://prove2.me/submissions/52a9c527-9821-4ebc-aa4b-e7b89bce0c5b

import Theorems.hex_c9.hex_c1.Thm_MetricTSPSublinear_claim_3_2_sharp
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3

open MetricTSPSublinear in
theorem solution {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (n : ℝ) * DoublingMST.mstWeight d ≤ ((n : ℝ) - 1) * MetricTSP.tspOpt d := by
  have h1 := claim_3_2_sharp d hd hn
  have h2 := le_trans (le_max_right _ _) (claim_3_3 d hd).1
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc (n : ℝ) * DoublingMST.mstWeight d ≤ 2 * ((n : ℝ) - 1) * cutLP d Finset.univ := h1
    _ = ((n : ℝ) - 1) * (2 * cutLP d Finset.univ) := by ring
    _ ≤ ((n : ℝ) - 1) * MetricTSP.tspOpt d := mul_le_mul_of_nonneg_left h2 hn1
