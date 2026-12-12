-- Prove2me | solution 1 for ImmanantMatching.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:49:30.954299+00:00
-- url     : https://prove2.me/submissions/3d07785d-f05c-41bd-aa06-5d5f0530b6e7

import Mathlib.Tactic.Positivity

theorem solution (x : Int) : x ^ 2 ≥ 0 := by positivity
