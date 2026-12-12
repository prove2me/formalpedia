-- Prove2me | solution 1 for GlobalTheory.QuadGenerator.isIntegral_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:34:28.115196+00:00
-- url     : https://prove2.me/submissions/4a11dba2-5262-4174-8249-e7e603c6c846

import Mathlib

theorem solution (n : ℤ) : IsIntegral ℤ (n : ℂ) := isIntegral_algebraMap (x := n)
