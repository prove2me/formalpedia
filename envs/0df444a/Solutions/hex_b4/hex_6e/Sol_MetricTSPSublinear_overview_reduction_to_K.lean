-- Prove2me | solution 1 for MetricTSPSublinear.overview_reduction_to_K
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:26:05.547331+00:00
-- url     : https://prove2.me/submissions/dffb1372-e86f-41c2-9e85-ffc6576aaf36

import Mathlib
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3

open MetricTSPSublinear

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) (η : ℝ) :
    ((2 - η) * DoublingMST.mstWeight d ≤ MetricTSP.tspOpt d →
        (1 - η) * DoublingMST.mstWeight d ≤ cutLP d Finset.univ) ∧
    (MetricTSP.tspOpt d ≤ (1 + η) * DoublingMST.mstWeight d →
        cutLP d Finset.univ ≤ (1 + η) / 2 * DoublingMST.mstWeight d) ∧
    ((1 - η) * DoublingMST.mstWeight d ≤ cutLP d Finset.univ →
        (2 - 2 * η) * DoublingMST.mstWeight d ≤ MetricTSP.tspOpt d) ∧
    (cutLP d Finset.univ ≤ (1 + η) / 2 * DoublingMST.mstWeight d →
        MetricTSP.tspOpt d ≤ (3 + η) / 2 * DoublingMST.mstWeight d) := by
  obtain ⟨hlo, hup⟩ := claim_3_3 d hd
  have h2K := (le_max_right _ _).trans hlo
  refine ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith⟩
