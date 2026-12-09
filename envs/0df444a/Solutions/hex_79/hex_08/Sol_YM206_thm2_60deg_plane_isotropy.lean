-- Prove2me | solution 1 for YM206.thm2_60deg_plane_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:23:41.156856+00:00
-- url     : https://prove2.me/submissions/d4af9d5b-b96d-44b0-954a-37d1e8cd9af0

theorem solution :
    -- Tri: 4 * (1/576) = 5 * (1/720)  <=> 4 * 720 = 5 * 576
    (4 * 720 = 5 * 576) ∧
    -- Rhombus: 4 * (13/288) = 5 * (13/360) <=> 4 * 13 * 360 = 5 * 13 * 288
    (4 * 13 * 360 = 5 * 13 * 288) ∧
    -- 2x2_Tri: 4 * (4/9) = 5 * (16/45) <=> 4 * 4 * 45 = 5 * 16 * 9
    (4 * 4 * 45 = 5 * 16 * 9) ∧
    -- Hexagon: 4 * (209/288) = 5 * (209/360) <=> 4 * 209 * 360 = 5 * 209 * 288
    (4 * 209 * 360 = 5 * 209 * 288) ∧
    -- Planar_Square_90 breaks 5/4 with exact positive defect 4320:
    -- 4 * (5/288) = 14400 / (288*720) < 18720 / (288*720) = 5 * (13/720)
    (4 * 5 * 720 + 4320 = 5 * 13 * 288) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
