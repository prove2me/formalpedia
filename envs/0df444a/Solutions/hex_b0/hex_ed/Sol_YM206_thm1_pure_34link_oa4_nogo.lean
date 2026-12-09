-- Prove2me | solution 1 for YM206.thm1_pure_34link_oa4_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:23:24.419035+00:00
-- url     : https://prove2.me/submissions/76281c45-eb6d-452f-9e96-44c87ea8253e

theorem solution :
    -- Tri: c0 = 1, c2 = -1/18, c4_ax = 1/720
    (7 * 720 * 1 + 2160 * 1 = 180 * 40) ∧
    -- Planar_Square_90: c0 = 3, c2 = -1/3, c4_ax = 13/720
    (7 * 720 * 3 + 2160 * 13 = 180 * 240) ∧
    -- Planar_Rhombus_60_120: c0 = 6, c2 = -2/3, c4_ax = 13/360 = 26/720
    (7 * 720 * 6 + 2160 * 26 = 180 * 480) ∧
    -- Bent_Tetra_Cycle_2_2: c0 = 3, c2 = -1/6, c4_ax = 1/240 = 3/720
    (7 * 720 * 3 + 2160 * 3 = 180 * 120) ∧
    -- Bent_Chair_2_4: c0 = 12, c2 = -1, c4_ax = 2/45 = 32/720
    (7 * 720 * 12 + 2160 * 32 = 180 * 720) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
