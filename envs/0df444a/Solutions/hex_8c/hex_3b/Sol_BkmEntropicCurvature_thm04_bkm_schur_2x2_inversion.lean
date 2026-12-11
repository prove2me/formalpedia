-- Prove2me | solution 1 for BkmEntropicCurvature.thm04_bkm_schur_2x2_inversion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:18:15.979091+00:00
-- url     : https://prove2.me/submissions/a0263bf0-0955-4bc7-be70-ec994363ac5f

theorem solution (p q : Int) (hp : p > 0) (hq : q > p) :
    let d := q * q - p * p
    (q * q + p * (-p) = d) /\ (q * (-p) + p * q = 0) /\
    (2 * q * q - 2 * d = 2 * p * p) /\ (d > 0) /\ (2 * p * p > 0) := by
  have hp2 : p * p > 0 := Int.mul_pos hp hp
  have hqp : q - p > 0 := by omega
  have hqplusp : q + p > 0 := by omega
  have hd : q * q - p * p > 0 := by
    have hfac : (q - p) * (q + p) = q * q - p * p := by grind
    have hpos := Int.mul_pos hqp hqplusp
    omega
  have h2p2 : 2 * p * p = 2 * (p * p) := by grind
  refine ⟨by grind, by grind, by grind, hd, by omega⟩
