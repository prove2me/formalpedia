-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kdd_odd_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:49:28.658305+00:00
-- url     : https://prove2.me/submissions/19667446-c98b-41ae-a2fc-08ad069fe7d9

theorem solution (k : Nat) (hk : 1 ≤ k) :
    2 ∣ (2 * (2 * k + 1) - 4) := by
  refine ⟨2 * k - 1, ?_⟩
  omega
