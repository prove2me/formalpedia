-- Prove2me | solution 1 for GraphProductCore.merge_gcd_dvd_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:43:47.24662+00:00
-- url     : https://prove2.me/submissions/708c9706-279a-4ffe-a4a3-223e29fdbbfe

theorem solution (g a b : Nat) (ha : g ∣ a) (hb : g ∣ b) :
    g ∣ (a + b) :=
  Nat.dvd_add ha hb
