-- Prove2me | solution 1 for FiniteFreeRootGaps.discriminant_dominates_deformed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:15:48.386869+00:00
-- url     : https://prove2.me/submissions/40a5865d-0811-40c3-aca2-a29ab49b6fde

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7
import Theorems.hex_68.hex_46.Thm_FiniteFreeRootGaps_int_sq_nonneg

open FiniteFreeRootGaps

theorem solution (mu U V : Int)
    (hmu : 3 ≤ mu) (hU : mu ≤ U) (hV : mu ≤ V) :
    let Delta := (U * U) * (V * V) + 18 * (U * V) - 4 * (U * U * U + V * V * V) - 27
    let Dmu   := (U * U) * (V * V) + mu * (mu + 3) * (U * V) - (mu + 1) * (U * U * U + V * V * V) - mu * mu * mu
    (mu - 3) * (mu - 3) * (mu - 3) * (mu + 1) ≤ Delta - Dmu := by
  simp only
  have hdiff : ((U * U) * (V * V) + 18 * (U * V) - 4 * (U * U * U + V * V * V) - 27) -
               ((U * U) * (V * V) + mu * (mu + 3) * (U * V) - (mu + 1) * (U * U * U + V * V * V) - mu * mu * mu) =
               (mu - 3) * (U * U * U + V * V * V - (mu + 6) * (U * V) + (mu * mu + 3 * mu + 9)) := by
    simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.add_mul, Int.one_mul]
    have e1 : mu * (mu * (U * V)) = mu * mu * (U * V) := by ac_rfl
    have e2 : mu * (6 * (U * V)) = 6 * (mu * (U * V)) := by ac_rfl
    have e4 : mu * 3 * (U * V) = 3 * (mu * (U * V)) := by ac_rfl
    have e5 : 3 * (6 * (U * V)) = 18 * (U * V) := by
      have : 3 * (6 * (U * V)) = (3 * 6) * (U * V) := by ac_rfl
      rw [this]; omega
    have e6 : mu * (mu * mu) = mu * mu * mu := by ac_rfl
    have e7 : mu * (3 * mu) = 3 * (mu * mu) := by ac_rfl
    have e8 : 3 * (3 * mu) = 9 * mu := by
      have : 3 * (3 * mu) = (3 * 3) * mu := by ac_rfl
      rw [this]; omega
    have e9 : mu * 9 = 9 * mu := Int.mul_comm mu 9
    rw [e1, e2, e4, e5, e6, e7, e8, e9]
    omega
  rw [hdiff]
  let a := U - mu
  let b := V - mu
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hUa : U = mu + a := by omega
  have hVb : V = mu + b := by omega
  have h2id :
      2 * (U * U * U + V * V * V - (mu + 6) * (U * V) + (mu * mu + 3 * mu + 9) -
           (mu - 3) * (mu - 3) * (mu + 1)) =
      2 * (a * a * a + b * b * b) +
      (mu + 6) * ((a - b) * (a - b)) +
      (5 * mu - 6) * (a * a + b * b) +
      4 * mu * (mu - 3) * (a + b) := by
    rw [hUa, hVb]
    have hcube : ∀ x : Int, (mu + x) * (mu + x) * (mu + x) =
        mu * mu * mu + 3 * (mu * mu * x) + 3 * (mu * (x * x)) + x * x * x := by
      intro x
      simp only [Int.add_mul, Int.mul_add]
      have c0 : mu * x * mu = mu * mu * x := by ac_rfl
      have c1 : x * mu * mu = mu * mu * x := by ac_rfl
      have c2 : x * x * mu = mu * (x * x) := by ac_rfl
      have c3 : x * mu * x = mu * (x * x) := by ac_rfl
      have c4 : mu * x * x = mu * (x * x) := by ac_rfl
      rw [c0, c1, c2, c3, c4]; omega
    rw [hcube a, hcube b]
    have hmid : (mu + 6) * ((mu + a) * (mu + b)) =
        mu * mu * mu + 6 * (mu * mu) + mu * mu * a + mu * mu * b +
        6 * (mu * a) + 6 * (mu * b) + mu * (a * b) + 6 * (a * b) := by
      simp only [Int.add_mul, Int.mul_add]
      have f0 : mu * (mu * mu) = mu * mu * mu := by ac_rfl
      have f1 : mu * (mu * b) = mu * mu * b := by ac_rfl
      have f2 : mu * (a * mu) = mu * mu * a := by ac_rfl
      have f5 : 6 * (a * mu) = 6 * (mu * a) := by ac_rfl
      rw [f0, f1, f2, f5]; omega
    have hm3 : (mu - 3) * (mu - 3) * (mu + 1) = mu * mu * mu - 5 * (mu * mu) + 3 * mu + 9 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_one]
      have f1 : mu * 3 * mu = 3 * (mu * mu) := by ac_rfl
      have f2 : 3 * mu * mu = 3 * (mu * mu) := by ac_rfl
      have f3 : mu * 3 = 3 * mu := Int.mul_comm mu 3
      rw [f1, f2, f3]; omega
    have hsq_gen : ∀ x y : Int, (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
      intro x y
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
    have hsq := hsq_gen a b
    rw [hmid, hm3, hsq]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have g3 : mu * (2 * (a * b)) = 2 * (mu * (a * b)) := by ac_rfl
    have g4 : 6 * (2 * (a * b)) = 12 * (a * b) := by
      have : 6 * (2 * (a * b)) = (6 * 2) * (a * b) := by ac_rfl
      rw [this]; omega
    have g5 : 4 * mu * mu * a = 4 * (mu * mu * a) := by ac_rfl
    have g6 : 4 * mu * mu * b = 4 * (mu * mu * b) := by ac_rfl
    have g7 : 4 * mu * 3 * a = 12 * (mu * a) := by
      have : 4 * mu * 3 * a = (4 * 3) * (mu * a) := by ac_rfl
      rw [this]; omega
    have g8 : 4 * mu * 3 * b = 12 * (mu * b) := by
      have : 4 * mu * 3 * b = (4 * 3) * (mu * b) := by ac_rfl
      rw [this]; omega
    have g9 : 5 * mu * (a * a) = 5 * (mu * (a * a)) := by ac_rfl
    have g10 : 5 * mu * (b * b) = 5 * (mu * (b * b)) := by ac_rfl
    rw [g3, g4, g5, g6, g7, g8, g9, g10]
    omega
  have h2nn : 0 ≤ 2 * (U * U * U + V * V * V - (mu + 6) * (U * V) + (mu * mu + 3 * mu + 9) -
                       (mu - 3) * (mu - 3) * (mu + 1)) := by
    rw [h2id]
    have t1 : 0 ≤ 2 * (a * a * a + b * b * b) := by
      have ta : 0 ≤ a * a * a := Int.mul_nonneg (int_sq_nonneg a) ha
      have tb : 0 ≤ b * b * b := Int.mul_nonneg (int_sq_nonneg b) hb
      omega
    have t2 : 0 ≤ (mu + 6) * ((a - b) * (a - b)) :=
      Int.mul_nonneg (by omega) (int_sq_nonneg (a - b))
    have t3 : 0 ≤ (5 * mu - 6) * (a * a + b * b) :=
      Int.mul_nonneg (by omega) (by have := int_sq_nonneg a; have := int_sq_nonneg b; omega)
    have t4 : 0 ≤ 4 * mu * (mu - 3) * (a + b) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  have hinner : (mu - 3) * (mu - 3) * (mu + 1) ≤
      U * U * U + V * V * V - (mu + 6) * (U * V) + (mu * mu + 3 * mu + 9) := by omega
  have hres := Int.mul_le_mul_of_nonneg_left hinner (by omega : 0 ≤ mu - 3)
  have hre : (mu - 3) * ((mu - 3) * (mu - 3) * (mu + 1)) =
             (mu - 3) * (mu - 3) * (mu - 3) * (mu + 1) := by ac_rfl
  rwa [hre] at hres
