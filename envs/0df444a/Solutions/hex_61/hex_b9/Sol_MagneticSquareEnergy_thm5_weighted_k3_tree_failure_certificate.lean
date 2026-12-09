-- Prove2me | solution 1 for MagneticSquareEnergy.thm5_weighted_k3_tree_failure_certificate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:35:48.215729+00:00
-- url     : https://prove2.me/submissions/81240bc4-5935-4a11-a2a2-f32701edee58

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem solution (t : Int) :
    (t * t * t - 201 * t - 200 = (t + 1) * (t * t - t - 200)) ∧
    (3 * 3 < 801) ∧
    (2 * (10 * 10 + 10 * 10 + 1 * 1) = 402) ∧
    (3 * 268 = 2 * 402) := by
  have hfac : t * t * t - 201 * t - 200 = (t + 1) * (t * t - t - 200) := by
    simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
    have h1 : t * (t * t) = t * t * t := (Int.mul_assoc t t t).symm
    have h2 : t * 200 = 200 * t := Int.mul_comm t 200
    omega
  exact ⟨hfac, by omega, by omega, by omega⟩
