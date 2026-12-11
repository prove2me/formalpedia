-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.cert_sharp_maxst_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:55:23.655389+00:00
-- url     : https://prove2.me/submissions/9d94ef45-71ea-40af-8c72-e638e89ef706

theorem solution :
    -- n = 3: 2*(sqrt(2) - 1) in (828425/10^6, 828435/10^6) <=> (2828425)^2 < 8 * (10^6)^2 < (2828435)^2
    ((2828425 : Nat) ^ 2 < 8 * 1000000 ^ 2 ∧ 8 * 1000000 ^ 2 < (2828435 : Nat) ^ 2) ∧
    -- n = 4: sqrt(3) - 1 in (732045/10^6, 732055/10^6) <=> (1732045)^2 < 3 * (10^6)^2 < (1732055)^2
    ((1732045 : Nat) ^ 2 < 3 * 1000000 ^ 2 ∧ 3 * 1000000 ^ 2 < (1732055 : Nat) ^ 2) ∧
    -- n = 5, 10, 17: exact d = r^2 and 2 / (r + 1) = p / q
    (4 = 2 ^ 2 ∧ 2 * 3 = 2 * (2 + 1) ∧ 9 = 3 ^ 2 ∧ 2 * 2 = 1 * (3 + 1) ∧ 16 = 4 ^ 2 ∧ 2 * 5 = 2 * (4 + 1)) ∧
    -- Delta = 3 Ramanujan bound (4*sqrt(2)-2)/7 in (522405/10^6, 522415/10^6) <=> (5656835)^2 < 32*(10^6)^2 < (5656905)^2
    ((5656835 : Nat) ^ 2 < 32 * 1000000 ^ 2 ∧ 32 * 1000000 ^ 2 < (5656905 : Nat) ^ 2) := by
  decide
