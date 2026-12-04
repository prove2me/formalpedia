-- Prove2me | solution 1 for DirichletLNonvanishingHalfPlaneThm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T10:10:01.842228+00:00
-- url     : https://prove2.me/submissions/d921099a-f92e-48b2-b45f-1bceea94df01


import Mathlib

theorem solution (sigma : Real) :
    (1 / 2 : Real) < sigma -> (1 / 2 : Real) < sigma := by exact fun h => h
