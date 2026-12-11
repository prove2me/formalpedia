-- Prove2me | solution 1 for BesselRatioRiccatiV3.riccati_derivative_and_turan_deficit_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:32:30.315161+00:00
-- url     : https://prove2.me/submissions/7bcd1587-abbd-4009-9dbf-87097e82defe

theorem solution
    (n q xN xD rN rD sN : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hxN : 0 < xN) (hxD : 0 < xD)
    (hrN : 0 < rN) (hrD : 0 < rD) (hsN : 0 < sN)
    (hsq : sN * sN = ((2 * n + q) * xD) * ((2 * n + q) * xD) + (2 * q * xN) * (2 * q * xN))
    (hr_lt : rN * ((2 * n + q) * xD + sN) < (2 * q * xN) * rD) :
    let derivCleared := q * xN * rD * rD - (2 * n + q) * xD * rN * rD - q * xN * rN * rN
    let turanCleared := q * xN * rD * rD - 2 * n * xD * rN * rD - q * xN * rN * rN
    (0 < derivCleared) ∧
    (turanCleared = derivCleared + q * xD * rN * rD) ∧
    (q * xD * rN * rD < turanCleared) := by
  have hA : 0 < (2 * n + q) * xD + sN := by
    have : 0 < (2 * n + q) * xD := Int.mul_pos (by omega) hxD
    omega
  -- Exact factorization:
  -- 2 * ((2n+q)*xD + sN) * derivCleared
  --   = ((2*q*xN)*rD - rN*((2n+q)*xD + sN)) * (rD*((2n+q)*xD + sN) + (2*q*xN)*rN) > 0!
  have hfac : 2 * ((2 * n + q) * xD + sN) *
      (q * xN * rD * rD - (2 * n + q) * xD * rN * rD - q * xN * rN * rN) =
      ((2 * q * xN) * rD - rN * ((2 * n + q) * xD + sN)) *
      (rD * ((2 * n + q) * xD + sN) + (2 * q * xN) * rN) := by
    grind
  have hpos_rhs : 0 < ((2 * q * xN) * rD - rN * ((2 * n + q) * xD + sN)) *
      (rD * ((2 * n + q) * xD + sN) + (2 * q * xN) * rN) := by
    have h1 : 0 < (2 * q * xN) * rD - rN * ((2 * n + q) * xD + sN) := by omega
    have h2 : 0 < rD * ((2 * n + q) * xD + sN) := Int.mul_pos hrD hA
    have h3 : 0 < (2 * q * xN) * rN := Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hq) hxN) hrN
    exact Int.mul_pos h1 (by omega)
  have hderiv : 0 < q * xN * rD * rD - (2 * n + q) * xD * rN * rD - q * xN * rN * rN := by
    by_cases h : 0 < q * xN * rD * rD - (2 * n + q) * xD * rN * rD - q * xN * rN * rN
    · exact h
    · have : 2 * ((2 * n + q) * xD + sN) *
          (q * xN * rD * rD - (2 * n + q) * xD * rN * rD - q * xN * rN * rN) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hdecomp :
      q * xN * rD * rD - 2 * n * xD * rN * rD - q * xN * rN * rN =
      (q * xN * rD * rD - (2 * n + q) * xD * rN * rD - q * xN * rN * rN) + q * xD * rN * rD := by
    grind
  exact ⟨hderiv, hdecomp, by omega⟩
