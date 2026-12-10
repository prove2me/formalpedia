-- Prove2me | solution 1 for BiasedGraphLorentzianWall.complete_signed_kn_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:03:07.961211+00:00
-- url     : https://prove2.me/submissions/1faa83ed-6c7a-4dfc-80a7-accd41b2a214

theorem solution (n : Nat) :
    (n ≤ 5 → n / 3 ≤ 1) ∧ (n ≥ 6 → n / 3 ≥ 2) := by
  constructor <;> intro h <;> omega
