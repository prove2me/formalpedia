-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kdd_even_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:49:45.207775+00:00
-- url     : https://prove2.me/submissions/98113e31-5c28-43c0-a9b3-2ba60d412d44

theorem solution (k : Nat) (hk : 2 ≤ k) :
    4 ∣ (2 * (2 * k) - 4) := by
  refine ⟨k - 1, ?_⟩
  omega
