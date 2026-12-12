-- Prove2me | solution 1 for CernyMarkovCore.deterministic_reset_threshold_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:39:30.959838+00:00
-- url     : https://prove2.me/submissions/3997d7d6-ed1d-4083-865e-5c52da5cdec0

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n d : Int) :
    1 + (n - 2) * (n - d) = (n - 1) * (n - 1) - d * (n - 2)
    ∧ (n - 1) * (n - 1) - (n - 2) * (n - 2) = 2 * n - 3 := by
  constructor
  · simp only [Int.mul_sub, Int.sub_mul]
    have : (n - 2) * d = d * (n - 2) := Int.mul_comm _ _
    simp only [Int.sub_mul, Int.mul_sub] at this
    omega
  · simp only [Int.mul_sub, Int.sub_mul]
    omega
