-- Prove2me | solution 2 for AllRLorentzKKTHamming.r3_clean_s0_3_all_Phi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:46:57.118776+00:00
-- url     : https://prove2.me/submissions/fb314ce2-84af-4a18-af77-113f45ac1d8f

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_55.hex_44.Thm_AllRLorentzKKTHamming_int_add_sq
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4
import Theorems.hex_ba.hex_fe.Thm_AllRLorentzKKTHamming_int_sq_nonneg
import Theorems.hex_6d.hex_61.Thm_AllRLorentzKKTHamming_int_sub_sq

open AllRLorentzKKTHamming

theorem solution (N : Int) (hN : 7276 ≤ N) :
    -- With s0 = 3, p2 = 52448/100000: c_tz * p2 = 3278 / 1000.
    -- cS = 9 - 2*(3278/1000) = 2444 / 1000.
    -- At Phi = N / 10000:
    --   cE * 10^7 = (-4*N + 6556*N/1000)*10^3 - 9/2 * 10^7 = 2556*N - 45000000
    --   c1 * 10^11 = N*(6*N - 10000)*1000 - 3278*N^2 = 2722*N^2 - 10000000*N
    -- Check 4 * (cS*1000) * (c1*10^11) - (cE*10^7)^2 > 0!
    -- Wait: (cE*10^7)^2 has scale 10^14; 4*(cS*1000)*(c1*10^11) has scale 10^14!
    let cE_sc : Int := 2556 * N - 45000000
    let c1_sc : Int := 2722 * (N * N) - 10000000 * N
    cE_sc * cE_sc < 4 * 2444 * c1_sc := by
  dsimp only
  have hk : 0 ≤ N - 7276 := by omega
  let k : Int := N - 7276
  have hN_eq : N = 7276 + k := by omega
  rw [hN_eq]
  have h1 : 2556 * (7276 + k) - 45000000 = 2556 * k - 26402544 := by omega
  have h2 : (2556 * k - 26402544) * (2556 * k - 26402544) =
            6533136 * (k * k) - 134969804928 * k + 697094329671936 := by
    rw [int_sub_sq]
    have a : (2556 * k) * (2556 * k) = 6533136 * (k * k) := by rw [int_mul4 2556 k 2556 k]; omega
    omega
  have h3 : (7276 + k) * (7276 + k) = 52940176 + 14552 * k + k * k := by
    rw [int_add_sq]; omega
  have h4 : 4 * 2444 * (2722 * (52940176 + 14552 * k + k * k) - 10000000 * (7276 + k)) =
            (9776 * (2722 * 52940176) - 9776 * (10000000 * 7276)) +
            (9776 * (2722 * 14552) - 9776 * 10000000) * k + (9776 * 2722) * (k * k) := by
    have c1 : (4 : Int) * 2444 = 9776 := by decide
    have c2 : 2722 * (52940176 + 14552 * k + k * k) =
              2722 * 52940176 + 2722 * (14552 * k) + 2722 * (k * k) := by
      rw [Int.mul_add, Int.mul_add]
    have c3 : 10000000 * (7276 + k) = 10000000 * 7276 + 10000000 * k := Int.mul_add _ _ _
    rw [c1, c2, c3, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
    have a1 : 9776 * (2722 * (k * k)) = (9776 * 2722) * (k * k) := by rw [← Int.mul_assoc]
    have a2 : 9776 * (2722 * (14552 * k)) = (9776 * (2722 * 14552)) * k := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc 9776 2722 14552]
    have a3 : 9776 * (10000000 * k) = (9776 * 10000000) * k := by rw [← Int.mul_assoc]
    rw [a1, a2, a3, Int.sub_mul]
    omega
  rw [h1, h2, h3, h4]
  have hk2 : 0 ≤ k * k := int_sq_nonneg k
  have hc0 : (697094329671936 : Int) < 9776 * (2722 * 52940176) - 9776 * (10000000 * 7276) := by decide
  have hc1 : (0 : Int) ≤ (9776 * (2722 * 14552) - 9776 * 10000000) + 134969804928 := by decide
  have hc2 : (0 : Int) ≤ (9776 * 2722) - 6533136 := by decide
  have t1 : 0 ≤ ((9776 * 2722) - 6533136) * (k * k) := Int.mul_nonneg hc2 hk2
  have t2 : 0 ≤ ((9776 * (2722 * 14552) - 9776 * 10000000) + 134969804928) * k := Int.mul_nonneg hc1 hk
  rw [Int.sub_mul] at t1
  rw [Int.add_mul] at t2
  omega
