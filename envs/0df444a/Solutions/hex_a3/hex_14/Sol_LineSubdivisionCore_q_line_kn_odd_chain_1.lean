-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kn_odd_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:47:31.165315+00:00
-- url     : https://prove2.me/submissions/f5d7e7b9-557c-40ac-bb93-1643841437fe

theorem solution (k : Nat) (hk : 2 ≤ k) :
    4 ∣ (2 * (2 * k + 1) - 6) := by
  refine ⟨k - 1, ?_⟩
  omega
