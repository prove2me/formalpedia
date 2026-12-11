-- Prove2me | solution 1 for BesselRatioRiccatiV3.gauss_cf_antitone_and_uniform_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:31:39.993706+00:00
-- url     : https://prove2.me/submissions/c112331d-c01b-4d80-aacf-bc6c8bfd48e0

import Theorems.hex_8b.hex_e9.Thm_BesselRatioRiccatiV3_lt_of_sq_lt_sq

open BesselRatioRiccatiV3

theorem solution
    (n q xN xD uN uD vN vD sN : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hxN : 0 < xN) (hxD : 0 < xD)
    (huD : 0 < uD) (hvD : 0 < vD)
    (huv : uN * vD < vN * uD)
    (hs : 0 < sN)
    (hsq : sN * sN = (n + 2 * q) * xD * ((n + 2 * q) * xD) + q * xN * (q * xN))
    (hu_ge : q * xN * uD ≤ uN * ((n + 2 * q) * xD + sN)) :
    let D_u := 2 * (n + q) * xD * uD + q * xN * uN
    let D_v := 2 * (n + q) * xD * vD + q * xN * vN
    (q * xN * uD * D_v - q * xN * vD * D_u = q * q * xN * xN * (vN * uD - uN * vD)) ∧
    (0 < q * q * xN * xN * (vN * uD - uN * vD)) ∧
    ((2 * (n + q) * xD) * (2 * (n + q) * xD) + (q * xN) * (q * xN) ≤ (n * xD + sN) * (n * xD + sN)) ∧
    ((n * xD + sN) * uD ≤ D_u) ∧
    ((n * xD + sN) * vD < D_v) ∧
    (((2 * (n + q) * xD) * (2 * (n + q) * xD) + (q * xN) * (q * xN)) * (uD * vD) < D_u * D_v) := by
  have hdiff :
      q * xN * uD * (2 * (n + q) * xD * vD + q * xN * vN) -
      q * xN * vD * (2 * (n + q) * xD * uD + q * xN * uN) =
      q * q * xN * xN * (vN * uD - uN * vD) := by grind
  have hpos_diff : 0 < q * q * xN * xN * (vN * uD - uN * vD) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hq hq) hxN) hxN) (by omega)
  have hs_gt : (n + 2 * q) * xD < sN := by
    have hqx : 0 < q * xN * (q * xN) := Int.mul_pos (Int.mul_pos hq hxN) (Int.mul_pos hq hxN)
    have h1 : 0 < (n + 2 * q) * xD := Int.mul_pos (by omega) hxD
    exact lt_of_sq_lt_sq ((n + 2 * q) * xD) sN h1 hs (by omega)
  have hbase_le :
      (2 * (n + q) * xD) * (2 * (n + q) * xD) + (q * xN) * (q * xN) ≤
      (n * xD + sN) * (n * xD + sN) := by
    have hnonneg : 0 ≤ 2 * n * xD * (sN - (n + 2 * q) * xD) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    grind
  -- Prove (n*xD + sN) * uD <= D_u by multiplying by ((n+2q)*xD + sN) > 0:
  -- Note (sN - (n+2q)*xD) * ((n+2q)*xD + sN) = q^2 * xN^2!
  have hfac_pos : 0 < (n + 2 * q) * xD + sN := by
    have : 0 < (n + 2 * q) * xD := Int.mul_pos (by omega) hxD
    omega
  have hDu : (n * xD + sN) * uD ≤ 2 * (n + q) * xD * uD + q * xN * uN := by
    have hge_nonneg : 0 ≤ q * xN * (uN * ((n + 2 * q) * xD + sN) - q * xN * uD) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hid : ((n + 2 * q) * xD + sN) * ((2 * (n + q) * xD * uD + q * xN * uN) - (n * xD + sN) * uD) =
        q * xN * (uN * ((n + 2 * q) * xD + sN) - q * xN * uD) := by
      clear hdiff hpos_diff hs_gt hbase_le hfac_pos hge_nonneg hn hq hxN hxD huD hvD huv hs hu_ge
      grind
    have hscaled : 0 ≤ ((n + 2 * q) * xD + sN) * ((2 * (n + q) * xD * uD + q * xN * uN) - (n * xD + sN) * uD) := by
      rw [hid]; exact hge_nonneg
    by_cases h : (n * xD + sN) * uD ≤ 2 * (n + q) * xD * uD + q * xN * uN
    · exact h
    · have hneg : ((n + 2 * q) * xD + sN) * ((2 * (n + q) * xD * uD + q * xN * uN) - (n * xD + sN) * uD) < 0 := by
        have : 0 < ((n + 2 * q) * xD + sN) * ((n * xD + sN) * uD - (2 * (n + q) * xD * uD + q * xN * uN)) :=
          Int.mul_pos hfac_pos (by omega)
        grind
      omega
  -- Prove (n*xD + sN) * vD < D_v strictly using uN*vD < vN*uD!
  have hDv : (n * xD + sN) * vD < 2 * (n + q) * xD * vD + q * xN * vN := by
    have h1 : (n * xD + sN) * uD * vD ≤ (2 * (n + q) * xD * uD + q * xN * uN) * vD := by
      have : 0 ≤ ((2 * (n + q) * xD * uD + q * xN * uN) - (n * xD + sN) * uD) * vD :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    have h2 : 0 < q * xN * (vN * uD - uN * vD) :=
      Int.mul_pos (Int.mul_pos hq hxN) (by omega)
    have h3 : 0 < uD * ((2 * (n + q) * xD * vD + q * xN * vN) - (n * xD + sN) * vD) := by grind
    by_cases h : (n * xD + sN) * vD < 2 * (n + q) * xD * vD + q * xN * vN
    · exact h
    · have : uD * ((2 * (n + q) * xD * vD + q * xN * vN) - (n * xD + sN) * vD) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  -- Combine hDu (nonneg * strict) and hDv into strict product bound!
  have hns_pos : 0 < n * xD + sN := by
    have : 0 ≤ n * xD := Int.mul_nonneg hn (by omega)
    omega
  have hprod1 : (n * xD + sN) * uD * ((n * xD + sN) * vD) <
      (2 * (n + q) * xD * uD + q * xN * uN) * (2 * (n + q) * xD * vD + q * xN * vN) := by
    have hA : 0 < (n * xD + sN) * uD := Int.mul_pos hns_pos huD
    have hB : 0 < (n * xD + sN) * vD := Int.mul_pos hns_pos hvD
    have hstep1 : (n * xD + sN) * uD * ((n * xD + sN) * vD) <
        (n * xD + sN) * uD * (2 * (n + q) * xD * vD + q * xN * vN) := by
      have : 0 < (n * xD + sN) * uD * ((2 * (n + q) * xD * vD + q * xN * vN) - (n * xD + sN) * vD) :=
        Int.mul_pos hA (by omega)
      grind
    have hstep2 : (n * xD + sN) * uD * (2 * (n + q) * xD * vD + q * xN * vN) ≤
        (2 * (n + q) * xD * uD + q * xN * uN) * (2 * (n + q) * xD * vD + q * xN * vN) := by
      have : 0 ≤ ((2 * (n + q) * xD * uD + q * xN * uN) - (n * xD + sN) * uD) *
          (2 * (n + q) * xD * vD + q * xN * vN) :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    omega
  have hprod0 : ((2 * (n + q) * xD) * (2 * (n + q) * xD) + (q * xN) * (q * xN)) * (uD * vD) ≤
      (n * xD + sN) * uD * ((n * xD + sN) * vD) := by
    have : 0 ≤ ((n * xD + sN) * (n * xD + sN) -
        ((2 * (n + q) * xD) * (2 * (n + q) * xD) + (q * xN) * (q * xN))) * (uD * vD) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    grind
  exact ⟨hdiff, hpos_diff, hbase_le, hDu, hDv, by omega⟩
