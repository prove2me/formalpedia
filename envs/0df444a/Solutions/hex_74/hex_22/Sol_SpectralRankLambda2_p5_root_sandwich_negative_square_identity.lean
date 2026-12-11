-- Prove2me | solution 1 for SpectralRankLambda2.p5_root_sandwich_negative_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:12:45.862829+00:00
-- url     : https://prove2.me/submissions/f0995e79-51fd-4a5e-b15b-b4658e350f57

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem solution
    (w0 w1 w2 w3 w4 : Int) :
    let S := w0 * w1 + w1 * w2 + w2 * w3 + w3 * w4
    let P := w0 * w1 * w3 * w4 + w2 * w1 * w3 * (w0 + w4)
    let denom := w1 + w3
    let tNum := w1 * w3 * (w0 + w4)
    tNum * tNum - S * tNum * denom + P * denom * denom =
      -(w1 * w3 * ((w0 * w1 - w3 * w4) * (w0 * w1 - w3 * w4))) := by
  intro S P denom tNum
  -- Notice the w₂ terms cancel identically:
  -- -(w₂*(w₁+w₃)) * (w₁*w₃*(w₀+w₄)) * (w₁+w₃) + (w₂*w₁*w₃*(w₀+w₄)) * (w₁+w₃)² = 0!
  have hw2 :
      (w1 * w2 + w2 * w3) * tNum * denom =
        (w2 * w1 * w3 * (w0 + w4)) * denom * denom := by
    have hfac : w1 * w2 + w2 * w3 = w2 * denom := by
      show w1 * w2 + w2 * w3 = w2 * (w1 + w3)
      rw [Int.mul_add]
      have : w1 * w2 = w2 * w1 := Int.mul_comm w1 w2
      rw [this]
    rw [hfac]
    have ht : w2 * w1 * w3 * (w0 + w4) = w2 * tNum := by
      show w2 * w1 * w3 * (w0 + w4) = w2 * (w1 * w3 * (w0 + w4))
      ac_rfl
    rw [ht]
    ac_rfl
  have hSsplit : S * tNum * denom =
      (w0 * w1 + w3 * w4) * tNum * denom + (w1 * w2 + w2 * w3) * tNum * denom := by
    show ((w0 * w1 + w1 * w2 + w2 * w3 + w3 * w4) * tNum) * denom = _
    have hs : w0 * w1 + w1 * w2 + w2 * w3 + w3 * w4 =
        (w0 * w1 + w3 * w4) + (w1 * w2 + w2 * w3) := by omega
    rw [hs, Int.add_mul, Int.add_mul]
  have hPsplit : P * denom * denom =
      (w0 * w1 * w3 * w4) * denom * denom + (w2 * w1 * w3 * (w0 + w4)) * denom * denom := by
    show ((w0 * w1 * w3 * w4 + w2 * w1 * w3 * (w0 + w4)) * denom) * denom = _
    rw [Int.add_mul, Int.add_mul]
  have hNoW2 :
      tNum * tNum - S * tNum * denom + P * denom * denom =
        (tNum - w0 * w1 * denom) * (tNum - w3 * w4 * denom) := by
    rw [hSsplit, hPsplit, hw2]
    have hfact : (tNum - w0 * w1 * denom) * (tNum - w3 * w4 * denom) =
        tNum * tNum - (w0 * w1 + w3 * w4) * tNum * denom + (w0 * w1 * w3 * w4) * denom * denom := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.add_mul]
      have e1 : tNum * (w3 * w4 * denom) = w3 * w4 * tNum * denom := by ac_rfl
      have e2 : w0 * w1 * denom * tNum = w0 * w1 * tNum * denom := by ac_rfl
      have e3 : w0 * w1 * denom * (w3 * w4 * denom) = w0 * w1 * w3 * w4 * denom * denom := by ac_rfl
      rw [e1, e2, e3]
      omega
    rw [hfact]
    omega
  have hF1 : tNum - w0 * w1 * denom = w1 * (w3 * w4 - w0 * w1) := by
    show w1 * w3 * (w0 + w4) - w0 * w1 * (w1 + w3) = w1 * (w3 * w4 - w0 * w1)
    rw [Int.mul_add, Int.mul_add, Int.mul_sub]
    have e1 : w1 * w3 * w0 = w0 * w1 * w3 := by ac_rfl
    have e2 : w1 * w3 * w4 = w1 * (w3 * w4) := by ac_rfl
    have e3 : w0 * w1 * w1 = w1 * (w0 * w1) := by ac_rfl
    rw [e1, e2, e3]
    omega
  have hF2 : tNum - w3 * w4 * denom = w3 * (w0 * w1 - w3 * w4) := by
    show w1 * w3 * (w0 + w4) - w3 * w4 * (w1 + w3) = w3 * (w0 * w1 - w3 * w4)
    rw [Int.mul_add, Int.mul_add, Int.mul_sub]
    have e1 : w1 * w3 * w4 = w3 * w4 * w1 := by ac_rfl
    have e2 : w1 * w3 * w0 = w3 * (w0 * w1) := by ac_rfl
    have e3 : w3 * w4 * w3 = w3 * (w3 * w4) := by ac_rfl
    rw [e1, e2, e3]
    omega
  rw [hNoW2, hF1, hF2]
  have hNeg : w3 * w4 - w0 * w1 = -(w0 * w1 - w3 * w4) := by omega
  rw [hNeg, Int.mul_neg, Int.neg_mul]
  have hProd : w1 * (w0 * w1 - w3 * w4) * (w3 * (w0 * w1 - w3 * w4)) =
      w1 * w3 * ((w0 * w1 - w3 * w4) * (w0 * w1 - w3 * w4)) := by ac_rfl
  rw [hProd]
