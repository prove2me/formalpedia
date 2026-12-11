-- Prove2me | solution 1 for BesselRatioRiccatiV3.riccati_two_param_residual_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:30:03.332143+00:00
-- url     : https://prove2.me/submissions/e122ef66-868f-4c7f-9b7c-e61091bada8c

theorem solution
    (nuN d aN b2N xN sN : Int) (hsq : sN * sN = b2N + xN * xN) :
    let lhsCleared :=
      (aN * sN + b2N) * d -
      sN * ((aN + sN) * (aN + sN) - (2 * nuN + d) * (aN + sN) - xN * xN)
    let rhsCleared :=
      (2 * nuN + d - 2 * aN) * xN * xN +
      ((2 * nuN + 2 * d) * aN - aN * aN - b2N) * sN +
      2 * b2N * (nuN + d - aN)
    lhsCleared = rhsCleared := by
  grind
