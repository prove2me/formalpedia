-- Prove2me | solution 1 for Airr_994VCY.OV100.rank2_pair_cs_amgm_sharp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:25:48.186347+00:00
-- url     : https://prove2.me/submissions/3c6c301f-c1d2-4199-9370-2c31029bd783

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_4e.hex_fe.Thm_Airr_994VCY_OV100_sq_nonneg

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D s t p q : Int)
    (hD : 0 < D) (hs0 : 0 ≤ s) (hsD : s ≤ D) (htD : t ≤ D)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp : D * p ≤ s * t) (hq : D * q ≤ (D - s) * (D - t)) :
    4 * (p * q) ≤ (D - s) * p + s * q := by
  have ht_bound : 4 * (t * (D - t)) ≤ D * D := by
    have hsq : 0 ≤ (D - 2 * t) * (D - 2 * t) := sq_nonneg (D - 2 * t)
    have hexp : (D - 2 * t) * (D - 2 * t) = D * D - 4 * (t * (D - t)) := by
      have c1 : t * D = D * t := Int.mul_comm t D
      have c2 : ∀ x : Int, D * (2 * x) = 2 * (D * x) := fun x => Int.mul_left_comm D 2 x
      have c3 : ∀ x : Int, t * (2 * x) = 2 * (t * x) := fun x => Int.mul_left_comm t 2 x
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, c2, c3, c1]
      omega
    omega
  have hdp0 : 0 ≤ D * p := Int.mul_nonneg (by omega) hp0
  have hmul : (D * p) * (D * q) ≤ (s * t) * ((D - s) * (D - t)) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hq hdp0)
      (Int.mul_le_mul_of_nonneg_right hp (Int.mul_nonneg (by omega) (by omega)))
  have hlhs : (D * p) * (D * q) = (D * D) * (p * q) := by
    rw [Int.mul_assoc, Int.mul_left_comm p D q, ← Int.mul_assoc]
  have hrhs : (s * t) * ((D - s) * (D - t)) = (s * (D - s)) * (t * (D - t)) := by
    rw [Int.mul_assoc, Int.mul_left_comm t (D - s) (D - t), ← Int.mul_assoc]
  rw [hlhs, hrhs] at hmul
  have hsDs : 0 ≤ s * (D - s) := Int.mul_nonneg hs0 (by omega)
  have h4 : 4 * ((D * D) * (p * q)) ≤ (s * (D - s)) * (D * D) := by
    have h4a : 4 * ((D * D) * (p * q)) ≤ 4 * ((s * (D - s)) * (t * (D - t))) :=
      Int.mul_le_mul_of_nonneg_left hmul (by decide)
    have h4b : 4 * ((s * (D - s)) * (t * (D - t))) = (s * (D - s)) * (4 * (t * (D - t))) := by
      rw [Int.mul_left_comm]
    have h4c : (s * (D - s)) * (4 * (t * (D - t))) ≤ (s * (D - s)) * (D * D) :=
      Int.mul_le_mul_of_nonneg_left ht_bound hsDs
    omega
  have h4pq_le_sDs : 4 * (p * q) ≤ s * (D - s) := by
    have hDDpos : 0 < D * D := Int.mul_pos hD hD
    have hre1 : 4 * ((D * D) * (p * q)) = (4 * (p * q)) * (D * D) := by
      rw [Int.mul_left_comm, Int.mul_comm (D * D)]
    rw [hre1] at h4
    rcases Int.le_total (4 * (p * q)) (s * (D - s)) with hle | hge
    · exact hle
    · rcases Int.lt_or_eq_of_le hge with hlt | heq
      · have : (s * (D - s)) * (D * D) < (4 * (p * q)) * (D * D) :=
          Int.mul_lt_mul_of_pos_right hlt hDDpos
        omega
      · omega
  have hsq_amgm : 0 ≤ ((D - s) * p - s * q) * ((D - s) * p - s * q) :=
    sq_nonneg ((D - s) * p - s * q)
  have hamgm : 4 * (s * (D - s)) * (p * q) ≤ ((D - s) * p + s * q) * ((D - s) * p + s * q) := by
    have hdiff : ((D - s) * p + s * q) * ((D - s) * p + s * q) -
        ((D - s) * p - s * q) * ((D - s) * p - s * q) = 4 * (s * (D - s)) * (p * q) := by
      have ha : ((D - s) * p + s * q) * ((D - s) * p + s * q) =
          ((D - s) * p) * ((D - s) * p) + 2 * (((D - s) * p) * (s * q)) + (s * q) * (s * q) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (s * q) ((D - s) * p)]; omega
      have hb : ((D - s) * p - s * q) * ((D - s) * p - s * q) =
          ((D - s) * p) * ((D - s) * p) - 2 * (((D - s) * p) * (s * q)) + (s * q) * (s * q) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (s * q) ((D - s) * p)]; omega
      have hc : ((D - s) * p) * (s * q) = (s * (D - s)) * (p * q) := by
        rw [Int.mul_assoc, Int.mul_left_comm p s q, ← Int.mul_assoc, Int.mul_comm (D - s) s]
      have hd : 4 * (s * (D - s)) * (p * q) = 4 * ((s * (D - s)) * (p * q)) :=
        Int.mul_assoc 4 (s * (D - s)) (p * q)
      omega
    omega
  have hpq0 : 0 ≤ p * q := Int.mul_nonneg hp0 hq0
  have hsq_cmp : (4 * (p * q)) * (4 * (p * q)) ≤ ((D - s) * p + s * q) * ((D - s) * p + s * q) := by
    have h1 : (4 * (p * q)) * (4 * (p * q)) = 4 * (4 * (p * q)) * (p * q) := by
      rw [← Int.mul_assoc (4 * (p * q)) 4 (p * q), Int.mul_comm (4 * (p * q)) 4]
    have h2 : 4 * (4 * (p * q)) * (p * q) ≤ 4 * (s * (D - s)) * (p * q) :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h4pq_le_sDs (by decide)) hpq0
    omega
  have hsum0 : 0 ≤ (D - s) * p + s * q := by
    have a1 : 0 ≤ (D - s) * p := Int.mul_nonneg (by omega) hp0
    have a2 : 0 ≤ s * q := Int.mul_nonneg hs0 hq0
    omega
  rcases Int.le_total (4 * (p * q)) ((D - s) * p + s * q) with hle | hge
  · exact hle
  · rcases Int.lt_or_eq_of_le hge with hlt | heq
    · have m1 : ((D - s) * p + s * q) * ((D - s) * p + s * q) ≤
          ((D - s) * p + s * q) * (4 * (p * q)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hsum0
      have m2 : ((D - s) * p + s * q) * (4 * (p * q)) <
          (4 * (p * q)) * (4 * (p * q)) :=
        Int.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    · omega
