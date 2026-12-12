-- Prove2me | solution 2 for SpecialFunctionMonotonicity.digamma_pade_sandwich_width_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:53:11.760859+00:00
-- url     : https://prove2.me/submissions/e67fbe21-29ee-4793-86b3-5b07b9ab9c81

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (uNum uDen : Int) (hu : 0 < uNum) (hd : 0 < uDen) :
    let A := 24 * uNum ^ 2
    uDen ^ 2 * (5 * A + 21 * uDen ^ 2) - 5 * uDen ^ 2 * A = 21 * uDen ^ 4 ∧
    0 < A * (5 * A + 21 * uDen ^ 2) ∧
    0 < 21 * uDen ^ 4 ∧
    (5 * 6 < 1 * 51 ∧ 51 - 30 = 21) := by
  intro A
  have hu2 : 0 < uNum ^ 2 := by
    have : uNum ^ 2 = uNum * uNum := by grind
    rw [this]; exact Int.mul_pos hu hu
  have hd2 : 0 < uDen ^ 2 := by
    have : uDen ^ 2 = uDen * uDen := by grind
    rw [this]; exact Int.mul_pos hd hd
  have hd4 : 0 < uDen ^ 4 := by
    have : uDen ^ 4 = uDen ^ 2 * uDen ^ 2 := by grind
    rw [this]; exact Int.mul_pos hd2 hd2
  have hden : 0 < A * (5 * A + 21 * uDen ^ 2) := Int.mul_pos (by omega) (by omega)
  exact ⟨by grind, hden, by omega, ⟨by decide, rfl⟩⟩
