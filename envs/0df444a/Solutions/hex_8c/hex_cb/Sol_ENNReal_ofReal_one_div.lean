-- Prove2me | solution 1 for ENNReal.ofReal_one_div
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:03:22.388856+00:00
-- url     : https://prove2.me/submissions/1190d30d-243e-481e-acce-246351879ca6

import Mathlib

theorem solution {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (1 / x) = 1 / (ENNReal.ofReal x) := by aesop

