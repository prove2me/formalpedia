-- Prove2me | solution 1 for Airr_994VCY.OV100.rank2_c22_dominance_end_to_end
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:26:16.027963+00:00
-- url     : https://prove2.me/submissions/83148572-8983-4de1-84d8-8e558bf01b4c

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_7a.hex_a6.Thm_Airr_994VCY_OV100_rank2_c22_half_equiv
import Theorems.hex_61.hex_4d.Thm_Airr_994VCY_OV100_rank2_pair_cs_amgm_sharp

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution
    (D lam1 lam2 : Int) (hD : 0 < D) (hl1 : 0 ≤ lam1) (hl2 : 0 ≤ lam2)
    (s1 s2 s3 t1 t2 t3 p1 p2 p3 q1 q2 q3 : Int)
    (hs1 : 0 ≤ s1 ∧ s1 ≤ D) (hs2 : 0 ≤ s2 ∧ s2 ≤ D) (hs3 : 0 ≤ s3 ∧ s3 ≤ D)
    (ht1 : 0 ≤ t1 ∧ t1 ≤ D) (ht2 : 0 ≤ t2 ∧ t2 ≤ D) (ht3 : 0 ≤ t3 ∧ t3 ≤ D)
    (hp1 : 0 ≤ p1 ∧ D * p1 ≤ s1 * t1) (hq1 : 0 ≤ q1 ∧ D * q1 ≤ (D - s1) * (D - t1))
    (hp2 : 0 ≤ p2 ∧ D * p2 ≤ s2 * t2) (hq2 : 0 ≤ q2 ∧ D * q2 ≤ (D - s2) * (D - t2))
    (hp3 : 0 ≤ p3 ∧ D * p3 ≤ s3 * t3) (hq3 : 0 ≤ q3 ∧ D * q3 ≤ (D - s3) * (D - t3)) :
    let Fv := ((D - s1) * p1 + s1 * q1) + ((D - s2) * p2 + s2 * q2) + ((D - s3) * p3 + s3 * q3)
    let Fu := ((D - t1) * p1 + t1 * q1) + ((D - t2) * p2 + t2 * q2) + ((D - t3) * p3 + t3 * q3)
    let K4 := 2 * (p1 * q1 + p2 * q2 + p3 * q3)
    let Cphi := lam1 * Fv + lam2 * Fu
    let C22 := Cphi - (lam1 + lam2) * K4
    Cphi ≤ 2 * C22 ∧ 0 ≤ Cphi := by
  have hv1 := rank2_pair_cs_amgm_sharp D s1 t1 p1 q1 hD hs1.1 hs1.2 ht1.2 hp1.1 hq1.1 hp1.2 hq1.2
  have hv2 := rank2_pair_cs_amgm_sharp D s2 t2 p2 q2 hD hs2.1 hs2.2 ht2.2 hp2.1 hq2.1 hp2.2 hq2.2
  have hv3 := rank2_pair_cs_amgm_sharp D s3 t3 p3 q3 hD hs3.1 hs3.2 ht3.2 hp3.1 hq3.1 hp3.2 hq3.2
  have hu1 := rank2_pair_cs_amgm_sharp D t1 s1 p1 q1 hD ht1.1 ht1.2 hs1.2 hp1.1 hq1.1
    (by rw [Int.mul_comm t1 s1]; exact hp1.2) (by rw [Int.mul_comm (D - t1) (D - s1)]; exact hq1.2)
  have hu2 := rank2_pair_cs_amgm_sharp D t2 s2 p2 q2 hD ht2.1 ht2.2 hs2.2 hp2.1 hq2.1
    (by rw [Int.mul_comm t2 s2]; exact hp2.2) (by rw [Int.mul_comm (D - t2) (D - s2)]; exact hq2.2)
  have hu3 := rank2_pair_cs_amgm_sharp D t3 s3 p3 q3 hD ht3.1 ht3.2 hs3.2 hp3.1 hq3.1
    (by rw [Int.mul_comm t3 s3]; exact hp3.2) (by rw [Int.mul_comm (D - t3) (D - s3)]; exact hq3.2)
  dsimp only
  have hK0 : 0 ≤ 2 * (p1 * q1 + p2 * q2 + p3 * q3) := by
    have a1 := Int.mul_nonneg hp1.1 hq1.1
    have a2 := Int.mul_nonneg hp2.1 hq2.1
    have a3 := Int.mul_nonneg hp3.1 hq3.1
    omega
  have hFv : 2 * (2 * (p1 * q1 + p2 * q2 + p3 * q3)) ≤
      ((D - s1) * p1 + s1 * q1) + ((D - s2) * p2 + s2 * q2) + ((D - s3) * p3 + s3 * q3) := by omega
  have hFu : 2 * (2 * (p1 * q1 + p2 * q2 + p3 * q3)) ≤
      ((D - t1) * p1 + t1 * q1) + ((D - t2) * p2 + t2 * q2) + ((D - t3) * p3 + t3 * q3) := by omega
  have hm1 := Int.mul_le_mul_of_nonneg_left hFv hl1
  have hm2 := Int.mul_le_mul_of_nonneg_left hFu hl2
  have hcomb : 2 * ((lam1 + lam2) * (2 * (p1 * q1 + p2 * q2 + p3 * q3))) ≤
      lam1 * (((D - s1) * p1 + s1 * q1) + ((D - s2) * p2 + s2 * q2) + ((D - s3) * p3 + s3 * q3)) +
      lam2 * (((D - t1) * p1 + t1 * q1) + ((D - t2) * p2 + t2 * q2) + ((D - t3) * p3 + t3 * q3)) := by
    have hdist : 2 * ((lam1 + lam2) * (2 * (p1 * q1 + p2 * q2 + p3 * q3))) =
        lam1 * (2 * (2 * (p1 * q1 + p2 * q2 + p3 * q3))) +
        lam2 * (2 * (2 * (p1 * q1 + p2 * q2 + p3 * q3))) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_left_comm 2 lam1, Int.mul_left_comm 2 lam2]
    omega
  have hnonneg : 0 ≤ (lam1 + lam2) * (2 * (p1 * q1 + p2 * q2 + p3 * q3)) :=
    Int.mul_nonneg (by omega) hK0
  refine ⟨(rank2_c22_half_equiv _ _).mp hcomb, by omega⟩
