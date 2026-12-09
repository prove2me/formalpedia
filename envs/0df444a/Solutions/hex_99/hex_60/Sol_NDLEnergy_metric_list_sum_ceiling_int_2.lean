-- Prove2me | solution 2 for NDLEnergy.metric_list_sum_ceiling_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:02:25.932658+00:00
-- url     : https://prove2.me/submissions/457d4f5a-4328-4b64-af60-236088471caf

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM
import Theorems.hex_28.hex_dd.Thm_NDLEnergy_metric_weighted_pair_bound

open NDLEnergy

theorem solution (n : Int) (xs : List (Int × Int × Int × Int))
    (hvalid : ∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2.2.2 ∧ n * p.1 ≤ p.2.1 + p.2.2.1) :
    n * metricQuadSum xs ≤ metricTransSum xs := by
  induction xs with
  | nil =>
    dsimp [metricQuadSum, metricTransSum]
    rw [Int.mul_zero]
    exact Int.le_refl 0
  | cons p xs ih =>
    rcases p with ⟨d, tu, tv, w⟩
    have hp := hvalid (d, tu, tv, w) (List.Mem.head xs)
    have htail : ∀ q ∈ xs, 0 ≤ q.1 ∧ 0 ≤ q.2.2.2 ∧ n * q.1 ≤ q.2.1 + q.2.2.1 :=
      fun q hq => hvalid q (List.Mem.tail _ hq)
    have hstep := metric_weighted_pair_bound n d tu tv w hp.1 hp.2.1 hp.2.2
    have hrec := ih htail
    dsimp [metricQuadSum, metricTransSum]
    rw [Int.mul_add]
    exact Int.add_le_add hstep hrec
