-- Prove2me | solution 2 for BkmEntropicCurvature.thm30_tau_bochner_n2_exact_det_all_tau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:24:37.948295+00:00
-- url     : https://prove2.me/submissions/1d929e53-ebb7-4ada-9596-e9a672e86cda

theorem solution (tau : Int) (htau : tau > 0) :
    let d := (1 + tau * tau) * (1 + tau * tau) * (1 + 4 * tau * tau)
           - 2 * (1 + tau * tau) * (1 + 4 * tau * tau)
           - (1 + tau * tau) * (1 + tau * tau)
           + 2 * ((1 - tau * tau) + 4 * tau * tau)
    (d = 4 * tau * tau * tau * tau * tau * tau) /\ (d > 0) := by
  have heq : (1 + tau * tau) * (1 + tau * tau) * (1 + 4 * tau * tau)
           - 2 * (1 + tau * tau) * (1 + 4 * tau * tau)
           - (1 + tau * tau) * (1 + tau * tau)
           + 2 * ((1 - tau * tau) + 4 * tau * tau)
           = 4 * tau * tau * tau * tau * tau * tau := by grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have ht2 : tau * tau > 0 := Int.mul_pos htau htau
  have ht4 : (tau * tau) * (tau * tau) > 0 := Int.mul_pos ht2 ht2
  have ht6 : (tau * tau) * (tau * tau) * (tau * tau) > 0 := Int.mul_pos ht4 ht2
  have hassoc : 4 * tau * tau * tau * tau * tau * tau = 4 * ((tau * tau) * (tau * tau) * (tau * tau)) := by grind
  omega
