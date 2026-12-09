-- Prove2me | solution 2 for SignedSimplicialBrouwer.fano_k2_cubic_lower_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:59:15.16293+00:00
-- url     : https://prove2.me/submissions/321e511f-d56d-4a77-bff2-0aa0c25458a6

theorem solution :
    ((649 : Int) * 649 * 649 - 10 * 100 * 649 * 649 + 24 * 10000 * 649 - 8 * 1000000 < 0)
    ∧ ((3 : Int) * 649 * 649 - 20 * 100 * 649 + 24 * 10000 > 0)
    ∧ ((6 : Int) * 649 - 20 * 100 > 0) := by
  decide
