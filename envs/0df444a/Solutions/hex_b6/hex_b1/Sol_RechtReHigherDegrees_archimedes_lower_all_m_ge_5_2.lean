-- Prove2me | solution 2 for RechtReHigherDegrees.archimedes_lower_all_m_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:32:00.796056+00:00
-- url     : https://prove2.me/submissions/e803763b-2f42-497a-aad4-e8067b8af659

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (m : Int) (hm : m ≥ 5) :
    (22 : Int) * 22 < 2 * 7 * 7 * m := by omega
