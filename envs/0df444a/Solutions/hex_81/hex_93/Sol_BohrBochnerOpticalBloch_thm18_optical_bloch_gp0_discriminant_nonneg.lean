-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm18_optical_bloch_gp0_discriminant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:38:08.03709+00:00
-- url     : https://prove2.me/submissions/f4fe8f09-598f-484f-8a53-97b7e0b48934

import Mathlib

theorem solution (gd gu Om : Int)
    (hgd : 0 < gd) (hgu : 0 < gu) :
    let b := -4 * (gd + gu) * (gd * gu - Om * Om)
    let a := 4 * gd * gu
    let c := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)
    b * b - 4 * a * c = 16 * (Om * Om * Om * Om * (gd + gu) * (gd + gu) +
                              4 * Om * Om * gd * gd * gd * gu) /\
    0 <= b * b - 4 * a * c := by
  intro b a c
  have e : b * b - 4 * a * c = 16 * (Om * Om * Om * Om * (gd + gu) * (gd + gu) +
                              4 * Om * Om * gd * gd * gd * gu) := by
    simp only [a, b, c]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : 0 ≤ Om * Om * Om * Om * (gd + gu) * (gd + gu) := by
    have : Om * Om * Om * Om * (gd + gu) * (gd + gu) = (Om * Om * (gd + gu)) * (Om * Om * (gd + gu)) := by ring
    rw [this]; exact mul_self_nonneg _
  have h2 : 0 ≤ 4 * Om * Om * gd * gd * gd * gu := by
    have h3 : 0 ≤ gd * gd * gd * gu := (mul_pos (mul_pos (mul_pos hgd hgd) hgd) hgu).le
    have := mul_nonneg (mul_self_nonneg Om) h3
    nlinarith
  linarith
