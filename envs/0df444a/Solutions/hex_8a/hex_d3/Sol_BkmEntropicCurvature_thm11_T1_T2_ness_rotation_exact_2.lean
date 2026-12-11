-- Prove2me | solution 2 for BkmEntropicCurvature.thm11_T1_T2_ness_rotation_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:19:56.808049+00:00
-- url     : https://prove2.me/submissions/5a56176b-dac2-4b46-8872-d1fe5b6414bd

theorem solution (g Om : Int) :
    let s2 := g * g + 4 * Om * Om
    let ny := -2 * Om
    let nz := g
    let ty := g
    let tz := 2 * Om
    -- (M_L * n)_y = g*ny + 2*Om*nz, (M_L * n)_z = -2*Om*ny + g*nz
    let lnn := ny * (g * ny + 2 * Om * nz) + nz * (-2 * Om * ny + g * nz)
    let ltt := ty * (g * ty + 2 * Om * tz) + tz * (-2 * Om * ty + g * tz)
    let lnt := ny * (g * ty + 2 * Om * tz) + nz * (-2 * Om * ty + g * tz)
    let ltn := ty * (g * ny + 2 * Om * nz) + tz * (-2 * Om * ny + g * nz)
    (lnn = g * s2) /\ (ltt = g * s2) /\ (lnt = -2 * Om * s2) /\ (ltn = 2 * Om * s2) := by
  refine ⟨by grind, by grind, by grind, by grind⟩
