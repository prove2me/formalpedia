-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.kantorovich_specht_all_theta_interpolation_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:30:01.288926+00:00
-- url     : https://prove2.me/submissions/bcf27c6c-19fc-492c-bf79-3410179a4497

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_ae.hex_83.Thm_PEnergyVectorChromaticSharp_chord_concavity_sum
import Theorems.hex_53.hex_a1.Thm_PEnergyVectorChromaticSharp_int_mul_pow
import Theorems.hex_11.hex_fd.Thm_PEnergyVectorChromaticSharp_int_pow_add
import Theorems.hex_dc.hex_2d.Thm_PEnergyVectorChromaticSharp_int_pow_le_pow
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg
import Theorems.hex_f9.hex_e3.Thm_PEnergyVectorChromaticSharp_int_pow_pos
import Theorems.hex_9e.hex_3d.Thm_PEnergyVectorChromaticSharp_sumPow_nonneg
import Theorems.hex_36.hex_d3.Thm_PEnergyVectorChromaticSharp_weighted_amgm_homogeneous_all_nat

open PEnergyVectorChromaticSharp

theorem solution
    (a c m : Nat) (ha : 1 ≤ a) (hc : 1 ≤ c) (A B : Int) (hA : 0 ≤ A) (hAB : A ≤ B)
    (ss : List Int) (hmem : ∀ s ∈ ss, A ≤ s ∧ s ≤ B) :
    let b := a + c
    let S_m := sumPow (m * b) ss
    let S_m1 := sumPow ((m + 1) * b) ss
    let S_p := sumPow (m * b + a) ss
    ((b : Int) ^ b) * ((B ^ a - A ^ a) ^ a) * ((B ^ b * A ^ a - A ^ b * B ^ a) ^ c)
        * (S_m1 ^ a) * (S_m ^ c)
      ≤ ((a : Int) ^ a) * ((c : Int) ^ c) * ((B ^ b - A ^ b) ^ b) * (S_p ^ b) := by
  intro b S_m S_m1 S_p
  have hB0 : 0 ≤ B := Int.le_trans hA hAB
  have hSm0 : 0 ≤ S_m := sumPow_nonneg A hA (m * b) ss (fun x hx => (hmem x hx).1)
  have hSm10 : 0 ≤ S_m1 := sumPow_nonneg A hA ((m + 1) * b) ss (fun x hx => (hmem x hx).1)
  have hSp0 : 0 ≤ S_p := sumPow_nonneg A hA (m * b + a) ss (fun x hx => (hmem x hx).1)
  have hBaA : 0 ≤ B ^ a - A ^ a := Int.sub_nonneg.mpr (int_pow_le_pow hA hAB a)
  have hBbA : 0 ≤ B ^ b - A ^ b := Int.sub_nonneg.mpr (int_pow_le_pow hA hAB b)
  have hcross : 0 ≤ B ^ b * A ^ a - A ^ b * B ^ a := by
    have hfac : B ^ b * A ^ a - A ^ b * B ^ a = (A ^ a * B ^ a) * (B ^ c - A ^ c) := by
      dsimp [b]; rw [int_pow_add B a c, int_pow_add A a c, Int.mul_sub]
      have t1 : B ^ a * B ^ c * A ^ a = A ^ a * B ^ a * B ^ c := by ac_rfl
      have t2 : A ^ a * A ^ c * B ^ a = A ^ a * B ^ a * A ^ c := by ac_rfl
      rw [t1, t2]
    rw [hfac]
    exact Int.mul_nonneg (Int.mul_nonneg (int_pow_nonneg A hA a) (int_pow_nonneg B hB0 a))
      (Int.sub_nonneg.mpr (int_pow_le_pow hA hAB c))
  let P : Int := (B ^ a - A ^ a) * S_m1
  let Q : Int := (B ^ b * A ^ a - A ^ b * B ^ a) * S_m
  let Rhs : Int := (B ^ b - A ^ b) * S_p
  have hP0 : 0 ≤ P := Int.mul_nonneg hBaA hSm10
  have hQ0 : 0 ≤ Q := Int.mul_nonneg hcross hSm0
  have hPQ_le : P + Q ≤ Rhs := chord_concavity_sum a c m A B hA ss hmem
  have hPQ0 : 0 ≤ P + Q := Int.add_nonneg hP0 hQ0
  have hPQ_pow : (P + Q) ^ b ≤ Rhs ^ b := int_pow_le_pow hPQ0 hPQ_le b
  have ha0 : (0 : Int) < (a : Int) := by omega
  have hc0 : (0 : Int) < (c : Int) := by omega
  let X : Int := (c : Int) * P
  let Y : Int := (a : Int) * Q
  have hX0 : 0 ≤ X := Int.mul_nonneg (by omega) hP0
  have hY0 : 0 ≤ Y := Int.mul_nonneg (by omega) hQ0
  have hamgm := weighted_amgm_homogeneous_all_nat c hc X Y hX0 hY0 a
  have hlin_xy : (a : Int) * X + (c : Int) * Y = ((a : Int) * (c : Int)) * (P + Q) := by
    dsimp [X, Y]; rw [Int.mul_add]; ac_rfl
  rw [hlin_xy, int_mul_pow ((a : Int) * (c : Int)) (P + Q) (a + c),
      int_mul_pow (a : Int) (c : Int) (a + c)] at hamgm
  have hlhs_xy :
      (((a + c : Nat) : Int) ^ (a + c)) * (X ^ a) * (Y ^ c) =
      ((a : Int) ^ c * (c : Int) ^ a) * ((((b : Int) ^ b) * P ^ a * Q ^ c)) := by
    dsimp [X, Y, b]
    rw [int_mul_pow (c : Int) P a, int_mul_pow (a : Int) Q c]; ac_rfl
  have hrhs_xy :
      (a : Int) ^ (a + c) * (c : Int) ^ (a + c) * (P + Q) ^ (a + c) =
      ((a : Int) ^ c * (c : Int) ^ a) * ((a : Int) ^ a * (c : Int) ^ c * (P + Q) ^ b) := by
    dsimp [b]
    rw [int_pow_add (a : Int) a c, int_pow_add (c : Int) a c]; ac_rfl
  rw [hlhs_xy, hrhs_xy] at hamgm
  have hpos_ac : 0 < (a : Int) ^ c * (c : Int) ^ a :=
    Int.mul_pos (int_pow_pos (by omega) c) (int_pow_pos (by omega) a)
  have hmid := Int.le_of_mul_le_mul_left hamgm hpos_ac
  have hfinal := Int.le_trans hmid
    (Int.mul_le_mul_of_nonneg_left hPQ_pow (Int.mul_nonneg (int_pow_nonneg _ (by omega) a) (int_pow_nonneg _ (by omega) c)))
  have eL : (b : Int) ^ b * P ^ a * Q ^ c =
      (b : Int) ^ b * (B ^ a - A ^ a) ^ a * (B ^ b * A ^ a - A ^ b * B ^ a) ^ c * S_m1 ^ a * S_m ^ c := by
    dsimp [P, Q]; rw [int_mul_pow _ S_m1 a, int_mul_pow _ S_m c]; ac_rfl
  have eR : (a : Int) ^ a * (c : Int) ^ c * Rhs ^ b =
      (a : Int) ^ a * (c : Int) ^ c * (B ^ b - A ^ b) ^ b * S_p ^ b := by
    dsimp [Rhs]; rw [int_mul_pow _ S_p b]; ac_rfl
  rw [← eL, ← eR]; exact hfinal
