-- Prove2me | solution 1 for MetricTSPSublinear.closed_walk_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:41:11.593856+00:00
-- url     : https://prove2.me/submissions/e793c497-6d1e-4f42-9b56-0e1110834998

import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2
import Theorems.hex_d0.hex_3e.Thm_MetricTSPSublinear_cutLP_le_half_cycle

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (k : ℕ) (f : Fin k → Fin n) (hf : Function.Surjective f) :
    max (DoublingMST.mstWeight d) (2 * cutLP d Finset.univ) ≤ ∑ i, d (f i) (f (finRotate k i)) := by
  have h1 := cutLP_le_half_cycle d hd Finset.univ k f
    (fun v => ⟨fun _ => hf v, fun _ => Finset.mem_univ v⟩)
  have h2 := (claim_3_2 d hd).1
  refine max_le ?_ ?_ <;> linarith
