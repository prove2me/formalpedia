-- Prove2me | solution 1 for ExpBias.OwnBias.nBiased_responses
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:22.163456+00:00
-- url     : https://prove2.me/submissions/cfea4e0b-d6c9-4903-a84e-78a38025ffee

import Mathlib
import Definitions.hex_98.hex_b8.Def_ExpBias_OwnBias_Model

open ExpBias.OwnBias

theorem solution (P : Params) (hP : P.Standing) :
    sigProb P (nBiased P) true * P.vS <
        joint P (nBiased P) true true * P.vW + joint P (nBiased P) false true * P.vN ∧
    (P.vS < (1 - (1 - postW P (nBiased P) false)) * P.vW +
          (1 - postW P (nBiased P) false) * P.vN ↔
        (P.vS - P.vN) / ((1 - lam P) * (P.vW - P.vS) + P.vS - P.vN) < P.p) ∧
    pHat P < (P.vS - P.vN) / ((1 - lam P) * (P.vW - P.vS) + P.vS - P.vN) := by
  have hl : 0 < lam P := sub_pos.mpr hP.one_lt_Lam
  have hc : 0 < 1 - lam P := by
    unfold lam
    linarith only [hP.Lam_lt_two]
  have hden : 0 < (1 - lam P) * (P.vW - P.vS) + P.vS - P.vN := by
    rw [add_sub_assoc]
    exact add_pos (mul_pos hc (sub_pos.mpr hP.vS_lt_vW)) (sub_pos.mpr hP.vN_lt_vS)
  refine ⟨?_, ?_, ?_⟩
  · simp [sigProb, joint, nBiased]
    exact mul_lt_mul_of_pos_left hP.vS_lt_vW (mul_pos hP.p_pos hl)
  · have hsig : 0 < sigProb P (nBiased P) false := by
      simp [sigProb, joint, nBiased]
      exact add_pos (mul_pos hP.p_pos hc) (sub_pos.mpr hP.p_lt_one)
    have hgain (q : ℝ) :
        P.vS < (1 - (1 - q)) * P.vW + (1 - q) * P.vN ↔
          P.vS - P.vN < q * (P.vW - P.vN) := by
      constructor <;> intro h <;> linarith only [h]
    rw [hgain, postW, div_mul_eq_mul_div, lt_div_iff₀ hsig, div_lt_iff₀ hden]
    simp [sigProb, joint, nBiased]
    constructor <;> intro h <;> linarith only [h]
  · unfold pHat
    apply div_lt_div_of_pos_left (sub_pos.mpr hP.vN_lt_vS) hden
    linarith only [mul_pos hl (sub_pos.mpr hP.vS_lt_vW)]
