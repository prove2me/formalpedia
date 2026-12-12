-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.dualPoly4s1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:22:44.337644+00:00
-- url     : https://prove2.me/submissions/b701acd3-b644-4268-8f69-093b7fe02ed3

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (s i : Nat) : 0 ≤ dualPoly4s1 s i := by
  unfold dualPoly4s1 altSign
  dsimp only
  cases Nat.decEq (i % 2) 0 with
  | isTrue heven =>
    simp only [heven, ↓reduceIte]
    let r : Nat := i / 2
    have hu : ((4 * s + 1 : Nat) : Int) - 2 * (i : Int) = 4 * ((s : Int) - (r : Int)) + 1 := by omega
    rw [hu]
    let d : Int := (s : Int) - (r : Int)
    have hfact : (4 * d + 1) * (4 * d + 1) + 2 * (4 * d + 1) - 1 - 2 * 1 =
        16 * (d * (d + 1)) := by
      have c : 4 * d * (4 * d) = (4 * 4) * (d * d) := by ac_rfl
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_add, c]
      omega
    rw [hfact]
    have hdd : 0 ≤ d * (d + 1) := by
      cases Int.decLe 0 d with
      | isTrue hd => exact Int.mul_nonneg hd (by omega)
      | isFalse hd =>
        have h1 : 0 ≤ (-d) * (-(d + 1)) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.neg_mul_neg] at h1; exact h1
    exact Int.mul_nonneg (by omega) hdd
  | isFalse hodd =>
    simp only [hodd, ↓reduceIte]
    let u : Int := ((4 * s + 1 : Nat) : Int) - 2 * (i : Int)
    have hsq : u * u + 2 * u - 1 - 2 * (-1) = (u + 1) * (u + 1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [hsq]
    cases Int.decLe 0 (u + 1) with
    | isTrue hu => exact Int.mul_nonneg hu hu
    | isFalse hu =>
      have h1 : 0 ≤ (-(u + 1)) * (-(u + 1)) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at h1; exact h1
