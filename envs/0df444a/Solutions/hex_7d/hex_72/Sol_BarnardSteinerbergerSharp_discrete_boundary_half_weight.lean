-- Prove2me | solution 1 for BarnardSteinerbergerSharp.discrete_boundary_half_weight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:51:33.9737+00:00
-- url     : https://prove2.me/submissions/5d5c1de0-4824-4457-b996-08607da12760

theorem solution (h : Int) :
    h * h + h * h = 2 * (h * h) := by omega
