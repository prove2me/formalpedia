-- Prove2me | solution 1 for SignedSimplicialBrouwer.fano_k2_cubic_lower_cert
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:17.746644+00:00
-- url     : https://prove2.me/submissions/0ea57b06-c6f1-40aa-b206-0476b4aa0037


theorem solution :
    ((649 : Int) * 649 * 649 - 10 * 100 * 649 * 649 + 24 * 10000 * 649 - 8 * 1000000 < 0)
    ∧ ((3 : Int) * 649 * 649 - 20 * 100 * 649 + 24 * 10000 > 0)
    ∧ ((6 : Int) * 649 - 20 * 100 > 0) := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
