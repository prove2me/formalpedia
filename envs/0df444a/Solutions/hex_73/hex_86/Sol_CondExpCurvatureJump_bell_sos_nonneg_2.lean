-- Prove2me | solution 2 for CondExpCurvatureJump.bell_sos_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:30:46.108709+00:00
-- url     : https://prove2.me/submissions/2314b06f-d5f6-4ee5-8d22-ffd871522b8d

import Mathlib.Tactic
import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (d a b : Int) (hd : 2 ≤ d) :
    0 ≤ 4 * d * bellG2Cleared d a b + 3 * (d - 2) * bellG1Cleared d a := by
  have key : 4 * d * bellG2Cleared d a b + 3 * (d - 2) * bellG1Cleared d a = 4 * d * bellSosRHS d a b := by
    unfold bellG2Cleared bellG1Cleared bellSosRHS
    ring
  rw [key]
  have hd0 : 0 ≤ d := by omega
  have hd2 : 0 ≤ d - 2 := by omega
  have : 0 ≤ bellSosRHS d a b := by
    unfold bellSosRHS
    have := mul_self_nonneg (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d)
    have := mul_self_nonneg ((d - 1) * (3 * d - 2) * a + d * (d - 2))
    have h1 := mul_nonneg (mul_nonneg hd0 hd2) (mul_self_nonneg (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d))
    have h2 := mul_nonneg hd0 (mul_self_nonneg ((d - 1) * (3 * d - 2) * a + d * (d - 2)))
    nlinarith
  positivity
