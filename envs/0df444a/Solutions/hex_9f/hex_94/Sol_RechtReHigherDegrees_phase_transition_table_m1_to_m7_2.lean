-- Prove2me | solution 2 for RechtReHigherDegrees.phase_transition_table_m1_to_m7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:32:46.523689+00:00
-- url     : https://prove2.me/submissions/13363cff-aded-40bb-ba22-9440e9af72da

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    -- Check finite gap sizes: (15 - 8) = 7 for m=6, (21 - 11) = 10 for m=7
    (15 : Int) - 8 = 7 ∧ (21 : Int) - 11 = 10 ∧
    -- Check 6 <= 7 < 8 (m=6 refuted at 6,7; proved >= 8) and 7 <= 10 < 11 (m=7 refuted at 7..10; proved >= 11)
    (6 : Int) < 8 ∧ (7 : Int) < 8 ∧ (10 : Int) < 11 := by decide
