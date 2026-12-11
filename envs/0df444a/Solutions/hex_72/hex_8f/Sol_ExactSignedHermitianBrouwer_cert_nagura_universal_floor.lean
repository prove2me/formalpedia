-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.cert_nagura_universal_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:08:09.326309+00:00
-- url     : https://prove2.me/submissions/557660c1-e5cf-4346-9d50-8e758b8d8b8b

theorem solution :
    ((156 : Nat) ^ 3 < 2 * 125 ^ 3) ∧
    (6 * 125 - 324 = 426) ∧
    ((852 : Nat) ^ 3 > 2 * 675 ^ 3) ∧
    (2 * 25 ^ 3 = 31250) := by
  decide
