-- Prove2me | solution 1 for QuantumMorphogenesis.T28_sub_unit_diffusion_breaking_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:24:27.866477+00:00
-- url     : https://prove2.me/submissions/c8c30967-ff28-426d-909d-b0887f75fe0f

import Mathlib

theorem solution :
    4 * 3 * (2 * 1 + 6 * 6 : Int) < (-24 : Int) * (-24) := by norm_num
