-- Prove2me | solution 1 for YM206.thm5_optical_backreaction_and_6link_escape
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:24:25.750295+00:00
-- url     : https://prove2.me/submissions/9620dd20-13c3-4f75-97cd-9f28e7020534

theorem solution :
    -- Sum of c0 across all 9 orbits equals sum of h_opt3 across all 9 orbits (= 131)
    (1 + 3 + 6 + 3 + 12 + 18 + 16 + 48 + 24 = 131) ∧
    -- 2x2_Tri breaks the 3+4-link No-Go with exact residual 240/7 (x 5040 = 172800)
    (7 * 720 * 16 + 2160 * 256 = 180 * 2560 + 240 * 720) ∧
    -- Hexagon breaks the 3+4-link No-Go with exact residual 480/7 (x 5040 = 345600)
    (7 * 720 * 18 + 2160 * 418 = 180 * 3600 + 480 * 720) ∧
    -- Total loops per site of minimal 3-orbit D4_Sym_Oa4: 32 + 48 + 32 = 112
    (32 + 48 + 32 = 112) :=
  ⟨rfl, rfl, rfl, rfl⟩
