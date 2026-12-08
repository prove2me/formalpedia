-- Prove2me | solution 1 for GraphProductCore.snf_chain_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:44:06.206164+00:00
-- url     : https://prove2.me/submissions/97fd941f-f901-40a2-b95f-e83b1cffb174

theorem solution (a b c : Nat) (h1 : a ∣ b) (h2 : b ∣ c) :
    a ∣ c :=
  Nat.dvd_trans h1 h2
