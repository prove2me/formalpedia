-- Prove2me | solution 1 for NDLEnergy.metric_list_sum_ceiling_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:48.416203+00:00
-- url     : https://prove2.me/submissions/7bd8de1b-3ee7-44aa-adfc-ae4243032640

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (n : Int) (xs : List (Int × Int × Int × Int))
    (hvalid : ∀ p ∈ xs, 0 ≤ p.1 ∧ 0 ≤ p.2.2.2 ∧ n * p.1 ≤ p.2.1 + p.2.2.1) :
    n * metricQuadSum xs ≤ metricTransSum xs := by
  induction xs with
  | nil => simp [metricQuadSum, metricTransSum]
  | cons p xs ih =>
    obtain ⟨d, tu, tv, w⟩ := p
    simp only [metricQuadSum, metricTransSum]
    have hp := hvalid (d, tu, tv, w) (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
    obtain ⟨hd, hw, hsum⟩ := hp
    have h := Int.mul_le_mul_of_nonneg_right hsum (Int.mul_nonneg hd hw)
    have e1 : n * (d * d * w + metricQuadSum xs) = n * d * (d * w) + n * metricQuadSum xs := by grind
    have e2 : (tu * d + tv * d) * w = (tu + tv) * (d * w) := by grind
    simp only at h
    rw [e1, e2]; omega
