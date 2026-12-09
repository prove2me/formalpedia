-- Prove2me | solution 1 for SignlessIncidenceSNFCore.turan_q_div_step2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:05:04.483082+00:00
-- url     : https://prove2.me/submissions/f98b6689-9025-4add-9f47-a738ac148db7

theorem solution (a m : Nat) :
    ((a - 1) * m) ∣ ((a - 1) * (m * m)) := by
  refine ⟨m, ?_⟩
  rw [Nat.mul_assoc]
