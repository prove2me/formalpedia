-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.opial_2end_sign_flip_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:40:19.150392+00:00
-- url     : https://prove2.me/submissions/2ca6142d-6459-4188-b5cd-c13d1167db8e

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (num den a b : Int) (hden : 0 < den) (hC : den ≤ num) :
    num * (((b.natAbs : Int) - (a.natAbs : Int)) ^ 2)
        - den * ((a.natAbs : Int) + (b.natAbs : Int))
              * (((b.natAbs : Int) - (a.natAbs : Int)).natAbs : Int)
      ≤ num * (b - a) ^ 2
        - den * ((a.natAbs : Int) + (b.natAbs : Int)) * ((b - a).natAbs : Int) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have h1 : (a.natAbs : Int) = a := by omega
    have h2 : (b.natAbs : Int) = b := by omega
    rw [h1, h2]; exact Int.le_refl _
  · have hA : (a.natAbs : Int) = a := by omega
    have hB : (b.natAbs : Int) = -b := by omega
    have hba : ((b - a).natAbs : Int) = a + (-b) := by omega
    rw [hA, hB, hba]
    by_cases hcmp : a ≤ -b
    · have habs : ((-b - a).natAbs : Int) = -b - a := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (a + -b) * (a + -b))
          - (num * (-b - a) ^ 2 - den * (a + -b) * (-b - a))
          = 2 * a * ((2 * num - den) * (-b) - den * a) := by grind
      have hterm : 0 ≤ (2 * num - den) * (-b) - den * a := by
        have h1 : den * (-b) ≤ (2 * num - den) * (-b) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * a ≤ den * (-b) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * a * ((2 * num - den) * (-b) - den * a) :=
        Int.mul_nonneg (by omega) hterm
      omega
    · have habs : ((-b - a).natAbs : Int) = a - (-b) := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (a + -b) * (a + -b))
          - (num * (-b - a) ^ 2 - den * (a + -b) * (a - -b))
          = 2 * (-b) * ((2 * num - den) * a - den * (-b)) := by grind
      have hterm : 0 ≤ (2 * num - den) * a - den * (-b) := by
        have h1 : den * a ≤ (2 * num - den) * a :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * (-b) ≤ den * a :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * (-b) * ((2 * num - den) * a - den * (-b)) :=
        Int.mul_nonneg (by omega) hterm
      omega
  · have hA : (a.natAbs : Int) = -a := by omega
    have hB : (b.natAbs : Int) = b := by omega
    have hba : ((b - a).natAbs : Int) = (-a) + b := by omega
    rw [hA, hB, hba]
    by_cases hcmp : -a ≤ b
    · have habs : ((b - -a).natAbs : Int) = b - (-a) := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (-a + b) * (-a + b))
          - (num * (b - -a) ^ 2 - den * (-a + b) * (b - -a))
          = 2 * (-a) * ((2 * num - den) * b - den * (-a)) := by grind
      have hterm : 0 ≤ (2 * num - den) * b - den * (-a) := by
        have h1 : den * b ≤ (2 * num - den) * b :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * (-a) ≤ den * b :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * (-a) * ((2 * num - den) * b - den * (-a)) :=
        Int.mul_nonneg (by omega) hterm
      omega
    · have habs : ((b - -a).natAbs : Int) = (-a) - b := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (-a + b) * (-a + b))
          - (num * (b - -a) ^ 2 - den * (-a + b) * (-a - b))
          = 2 * b * ((2 * num - den) * (-a) - den * b) := by grind
      have hterm : 0 ≤ (2 * num - den) * (-a) - den * b := by
        have h1 : den * (-a) ≤ (2 * num - den) * (-a) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * b ≤ den * (-a) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * b * ((2 * num - den) * (-a) - den * b) :=
        Int.mul_nonneg (by omega) hterm
      omega
  · have h1 : (a.natAbs : Int) = -a := by omega
    have h2 : (b.natAbs : Int) = -b := by omega
    have h3 : (((-b) - (-a)).natAbs : Int) = ((b - a).natAbs : Int) := by omega
    rw [h1, h2, h3]
    have h4 : (-b - -a) ^ 2 = (b - a) ^ 2 := by grind
    rw [h4]; exact Int.le_refl _
