-- Prove2me | solution 1 for BesselRatioRiccatiV3.cf_two_step_lower_endpoint_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:32:13.462768+00:00
-- url     : https://prove2.me/submissions/0f0bb1e5-0883-40e0-a6eb-c747eec9e18f

import Theorems.hex_8b.hex_e9.Thm_BesselRatioRiccatiV3_lt_of_sq_lt_sq

open BesselRatioRiccatiV3

theorem solution
    (n q xN uN uD s1 s3 : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN) (huD : 0 < uD)
    (hs1 : 0 < s1) (hs3 : 0 < s3)
    (hq1 : s1 * s1 = (n + q) * (n + q) + xN * xN)
    (hq3 : s3 * s3 = (n + 3 * q) * (n + 3 * q) + xN * xN)
    (hu_ge : ((n + 3 * q) + s3) * uN ≥ xN * uD) :
    let D1 := 2 * (n + 2 * q) * uD + xN * uN
    (s1 < s3) ∧
    (0 < D1) ∧
    (((n + q) + s1) * uD < D1) ∧
    (2 * (n + q) * D1 + xN * xN * uD < ((n + q) + s1) * D1) := by
  have hs13_sq : s1 * s1 < s3 * s3 := by
    have : 0 < 4 * q * (n + 2 * q) := Int.mul_pos (by omega) (by omega)
    grind
  have hs13 : s1 < s3 := lt_of_sq_lt_sq s1 s3 hs1 hs3 hs13_sq
  -- Step 1: Multiply D1 by ((n+3q)+s3) > 0:
  --   ((n+3q)+s3) * D1 >= ((n+3q)+s3)*2*(n+2q)*uD + xN^2*uD
  --                     = ((n+3q)+s3) * ((n+q)+s3) * uD  (using xN^2 = s3^2 - (n+3q)^2)
  have hfac3 : 2 * (n + 2 * q) * ((n + 3 * q) + s3) + xN * xN =
      ((n + 3 * q) + s3) * ((n + q) + s3) := by
    grind
  have hD1_ge_s3 : ((n + 3 * q) + s3) * (2 * (n + 2 * q) * uD + xN * uN) ≥
      ((n + 3 * q) + s3) * (((n + q) + s3) * uD) := by
    have hmul : xN * (((n + 3 * q) + s3) * uN) ≥ xN * (xN * uD) :=
      Int.mul_le_mul_of_nonneg_left hu_ge (by omega)
    have hL : ((n + 3 * q) + s3) * (2 * (n + 2 * q) * uD + xN * uN) =
        2 * (n + 2 * q) * ((n + 3 * q) + s3) * uD + xN * (((n + 3 * q) + s3) * uN) := by grind
    have hR : ((n + 3 * q) + s3) * (((n + q) + s3) * uD) =
        2 * (n + 2 * q) * ((n + 3 * q) + s3) * uD + xN * (xN * uD) := by
      have hfac3' := congrArg (· * uD) hfac3
      grind
    omega
  have hD1_ge : ((n + q) + s3) * uD ≤ 2 * (n + 2 * q) * uD + xN * uN := by
    by_cases h : ((n + q) + s3) * uD ≤ 2 * (n + 2 * q) * uD + xN * uN
    · exact h
    · have hpos : 0 < (n + 3 * q) + s3 := by omega
      have hlt : ((n + 3 * q) + s3) * (2 * (n + 2 * q) * uD + xN * uN) <
          ((n + 3 * q) + s3) * (((n + q) + s3) * uD) :=
        Int.mul_lt_mul_of_pos_left (by omega) hpos
      omega
  have hgap : ((n + q) + s1) * uD < ((n + q) + s3) * uD :=
    Int.mul_lt_mul_of_pos_right (by omega) huD
  have hD1_gt : ((n + q) + s1) * uD < 2 * (n + 2 * q) * uD + xN * uN := by omega
  have hD1_pos : 0 < 2 * (n + 2 * q) * uD + xN * uN := by
    have : 0 < ((n + q) + s1) * uD := Int.mul_pos (by omega) huD
    omega
  -- Step 2: 2*(n+q)*D1 + xN^2*uD < ((n+q)+s1)*D1
  --   <=> xN^2*uD < (s1 - (n+q)) * D1
  --   Since xN^2 = (s1 - (n+q))*(s1 + (n+q)) and s1 > n+q, this is exactly (n+q+s1)*uD < D1!
  have hs1_gt : n + q < s1 := by
    have hx2 : 0 < xN * xN := Int.mul_pos hx hx
    exact lt_of_sq_lt_sq (n + q) s1 (by omega) hs1 (by omega)
  have hstep2 : (s1 - (n + q)) * (((n + q) + s1) * uD) <
      (s1 - (n + q)) * (2 * (n + 2 * q) * uD + xN * uN) :=
    Int.mul_lt_mul_of_pos_left hD1_gt (by omega)
  have hx2_fac : (s1 - (n + q)) * (((n + q) + s1) * uD) = xN * xN * uD := by grind
  refine ⟨hs13, hD1_pos, hD1_gt, ?_⟩
  grind
