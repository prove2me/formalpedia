-- Prove2me | solution 1 for TwinModuleCore.snf_chain_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:22:27.235189+00:00
-- url     : https://prove2.me/submissions/51290cbf-4287-4c0e-9340-63026d4afc7f

theorem solution (a b c : Nat) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c :=
  Nat.dvd_trans h1 h2
