-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_dim3_bridge_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:59:22.000984+00:00
-- url     : https://prove2.me/submissions/ef43155d-d236-47c7-b161-fd324164294c

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF
import Theorems.hex_a2.hex_21.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_le_of_cube_le
import Theorems.hex_79.hex_65.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_mul_pow
import Theorems.hex_d3.hex_45.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_pow_mono_le
import Theorems.hex_bf.hex_d0.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_pow_mul
import Theorems.hex_68.hex_d4.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_pow_nonneg
import Theorems.hex_0a.hex_65.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_sq_nonneg
import Theorems.hex_33.hex_42.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm2_bridge_discriminant_nonneg
import Theorems.hex_87.hex_2d.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm2_cubic_amgm_identity

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (u tau S : Int)
    (hu : 0 ≤ u) (huS : u ≤ S) (htau : 0 ≤ tau) :
    2 * u ^ 2 * (S - tau) * (4 * S * tau ^ 2 + 4 * S ^ 2 * tau + u ^ 3) ≤
    3 * S ^ 3 * (8 * tau ^ 3 + u ^ 3) := by
  have hS : 0 ≤ S := by omega
  let A : Int := 8 * S * (u ^ 2 + 3 * S ^ 2)
  let B : Int := 2 * u ^ 2 * (4 * S ^ 3 - u ^ 3)
  let C : Int := S * u ^ 3 * (3 * S ^ 2 - 2 * u ^ 2)
  have hu2 : 0 ≤ u ^ 2 := int_pow_nonneg hu 2
  have hu3 : 0 ≤ u ^ 3 := int_pow_nonneg hu 3
  have hu2S2 : u ^ 2 ≤ S ^ 2 := int_pow_mono_le hu huS 2
  have hu3S3 : u ^ 3 ≤ S ^ 3 := int_pow_mono_le hu huS 3
  have hA : 0 ≤ A := Int.mul_nonneg (Int.mul_nonneg (by decide) hS) (by omega)
  have hB : 0 ≤ B := Int.mul_nonneg (Int.mul_nonneg (by decide) hu2) (by omega)
  have hC : 0 ≤ C := Int.mul_nonneg (Int.mul_nonneg hS hu3) (by omega)
  have hX : 0 ≤ A * tau ^ 3 := Int.mul_nonneg hA (int_pow_nonneg htau 3)
  have hBt : 0 ≤ B * tau := Int.mul_nonneg hB htau
  have hdisc_raw := thm2_bridge_discriminant_nonneg u S hu huS
  have hdisc : 4 * B ^ 3 ≤ 27 * A * C ^ 2 := by
    have hAC2 : 27 * A * C ^ 2 =
        8 * u ^ 6 * (27 * S ^ 3 * (u ^ 2 + 3 * S ^ 2) * (3 * S ^ 2 - 2 * u ^ 2) ^ 2) := by
      dsimp only [A, C]
      rw [int_pow_mul, int_pow_mul]
      have pu : (u ^ 3) ^ 2 = u ^ 6 := by
        rw [Int.pow_succ (u^3) 1, Int.pow_one, int_mul_pow u 3 3]
      have pS : S * S ^ 2 = S ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
      rw [pu, ← pS]; ac_rfl
    have h4B3 : 4 * B ^ 3 = 8 * u ^ 6 * (4 * (4 * S ^ 3 - u ^ 3) ^ 3) := by
      dsimp only [B]
      rw [int_pow_mul, int_pow_mul]
      have pu : (u ^ 2) ^ 3 = u ^ 6 := by
        rw [Int.pow_succ (u^2) 2, Int.pow_succ (u^2) 1, Int.pow_one, int_mul_pow u 2 2, int_mul_pow u 4 2]
      have h23 : (2 : Int) ^ 3 = 8 := by decide
      rw [pu, h23]; ac_rfl
    rw [hAC2, h4B3]
    have hfac : 0 ≤ 8 * u ^ 6 := Int.mul_nonneg (by decide) (int_pow_nonneg hu 6)
    have hmul := Int.mul_nonneg hfac hdisc_raw
    rw [Int.mul_sub] at hmul
    omega
  have hcube : (B * tau) ^ 3 ≤ (A * tau ^ 3 + C) ^ 3 := by
    have h_id := thm2_cubic_amgm_identity (A * tau ^ 3) C
    have hsq : 0 ≤ (2 * (A * tau ^ 3) - C) ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]; exact int_sq_nonneg _
    have hterm1 : 0 ≤ (2 * (A * tau ^ 3) - C) ^ 2 * (A * tau ^ 3 + 4 * C) :=
      Int.mul_nonneg hsq (by omega)
    have htau3 : 0 ≤ tau ^ 3 := int_pow_nonneg htau 3
    have hterm2 : 0 ≤ tau ^ 3 * (27 * A * C ^ 2 - 4 * B ^ 3) :=
      Int.mul_nonneg htau3 (by omega)
    have hBt3 : 4 * (B * tau) ^ 3 = 4 * B ^ 3 * tau ^ 3 := by
      rw [int_pow_mul]; ac_rfl
    have h27 : 27 * (A * tau ^ 3) * C ^ 2 = tau ^ 3 * (27 * A * C ^ 2) := by ac_rfl
    have h4B : tau ^ 3 * (4 * B ^ 3) = 4 * B ^ 3 * tau ^ 3 := by ac_rfl
    rw [Int.mul_sub] at hterm2
    omega
  have hlin : B * tau ≤ A * tau ^ 3 + C := int_le_of_cube_le hBt (by omega) hcube
  have hrew : 3 * S ^ 3 * (8 * tau ^ 3 + u ^ 3)
      - 2 * u ^ 2 * (S - tau) * (4 * S * tau ^ 2 + 4 * S ^ 2 * tau + u ^ 3) =
      A * tau ^ 3 + C - B * tau := by
    dsimp only [A, B, C]
    have hL : (S - tau) * (4 * S * tau ^ 2 + 4 * S ^ 2 * tau + u ^ 3) =
        4 * (S ^ 3 * tau) + S * u ^ 3 - 4 * (S * tau ^ 3) - tau * u ^ 3 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have q1 : S * (4 * S * tau ^ 2) = 4 * (S ^ 2 * tau ^ 2) := by
        have hS2 : S * S = S ^ 2 := by simp [Int.pow_succ, Int.pow_zero]
        rw [← hS2]; ac_rfl
      have q2 : S * (4 * S ^ 2 * tau) = 4 * (S ^ 3 * tau) := by
        have hS3 : S * S ^ 2 = S ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
        rw [← hS3]; ac_rfl
      have q3 : tau * (4 * S * tau ^ 2) = 4 * (S * tau ^ 3) := by
        have ht3 : tau * tau ^ 2 = tau ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
        rw [← ht3]; ac_rfl
      have q4 : tau * (4 * S ^ 2 * tau) = 4 * (S ^ 2 * tau ^ 2) := by
        have ht2 : tau * tau = tau ^ 2 := by simp [Int.pow_succ, Int.pow_zero]
        rw [← ht2]; ac_rfl
      omega
    rw [Int.mul_assoc (2 * u ^ 2), hL]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have u5 : u ^ 2 * u ^ 3 = u ^ 5 := int_mul_pow u 2 3
    have s3 : S * S ^ 2 = S ^ 3 := by rw [Int.mul_comm, ← Int.pow_succ]
    have p1 : 3 * S ^ 3 * (8 * tau ^ 3) = 24 * (S ^ 3 * tau ^ 3) := by
      have h24 : (3 : Int) * 8 = 24 := rfl; rw [← h24]; ac_rfl
    have p2 : 3 * S ^ 3 * u ^ 3 = 3 * (S ^ 3 * u ^ 3) := by ac_rfl
    have p3 : 2 * u ^ 2 * (4 * (S ^ 3 * tau)) = 8 * (S ^ 3 * u ^ 2 * tau) := by
      have h8 : (2 : Int) * 4 = 8 := rfl; rw [← h8]; ac_rfl
    have p4 : 2 * u ^ 2 * (S * u ^ 3) = 2 * (S * u ^ 5) := by rw [← u5]; ac_rfl
    have p5 : 2 * u ^ 2 * (4 * (S * tau ^ 3)) = 8 * (S * u ^ 2 * tau ^ 3) := by
      have h8 : (2 : Int) * 4 = 8 := rfl; rw [← h8]; ac_rfl
    have p6 : 2 * u ^ 2 * (tau * u ^ 3) = 2 * (u ^ 5 * tau) := by rw [← u5]; ac_rfl
    have p7 : 8 * S * u ^ 2 * tau ^ 3 = 8 * (S * u ^ 2 * tau ^ 3) := by ac_rfl
    have p8 : 8 * S * (3 * S ^ 2) * tau ^ 3 = 24 * (S ^ 3 * tau ^ 3) := by
      have h24 : (8 : Int) * 3 = 24 := rfl; rw [← h24, ← s3]; ac_rfl
    have p9 : S * u ^ 3 * (3 * S ^ 2) = 3 * (S ^ 3 * u ^ 3) := by rw [← s3]; ac_rfl
    have p10 : S * u ^ 3 * (2 * u ^ 2) = 2 * (S * u ^ 5) := by rw [← u5]; ac_rfl
    have p11 : 2 * u ^ 2 * (4 * S ^ 3) * tau = 8 * (S ^ 3 * u ^ 2 * tau) := by
      have h8 : (2 : Int) * 4 = 8 := rfl; rw [← h8]; ac_rfl
    have p12 : 2 * u ^ 2 * u ^ 3 * tau = 2 * (u ^ 5 * tau) := by rw [← u5]; ac_rfl
    omega
  omega
