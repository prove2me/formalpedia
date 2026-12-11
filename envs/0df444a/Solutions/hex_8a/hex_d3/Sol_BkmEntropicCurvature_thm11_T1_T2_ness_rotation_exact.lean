-- Prove2me | solution 1 for BkmEntropicCurvature.thm11_T1_T2_ness_rotation_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:16:51.648245+00:00
-- url     : https://prove2.me/submissions/bca5ee54-c811-4e85-8454-23ada7ac5ea1

import Mathlib.Tactic
theorem solution (g Om : Int) :
    let s2 := g * g + 4 * Om * Om
    let ny := -2 * Om
    let nz := g
    let ty := g
    let tz := 2 * Om
    let lnn := ny * (g * ny + 2 * Om * nz) + nz * (-2 * Om * ny + g * nz)
    let ltt := ty * (g * ty + 2 * Om * tz) + tz * (-2 * Om * ty + g * tz)
    let lnt := ny * (g * ty + 2 * Om * tz) + nz * (-2 * Om * ty + g * tz)
    let ltn := ty * (g * ny + 2 * Om * nz) + tz * (-2 * Om * ny + g * nz)
    (lnn = g * s2) /\ (ltt = g * s2) /\ (lnt = -2 * Om * s2) /\ (ltn = 2 * Om * s2) := by
  intro s2 ny nz ty tz lnn ltt lnt ltn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [s2, lnn, ltt, lnt, ltn, ny, nz, ty, tz] <;> ring
