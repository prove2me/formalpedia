-- Prove2me | solution 1 for IndepPolyCollapseCore.s15_exact_coeffs_and_nonunimodal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:11:34.794323+00:00
-- url     : https://prove2.me/submissions/fb32ea7c-98f6-47cb-be6f-00ac9a9295eb

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution :
    polyTrim polyS15 = [1, 15, 14, 16, 9, 2] ∧
    isUnimodal polyS15 = false := ⟨rfl, rfl⟩
