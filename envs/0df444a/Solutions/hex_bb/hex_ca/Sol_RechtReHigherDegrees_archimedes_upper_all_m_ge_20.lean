-- Prove2me | solution 1 for RechtReHigherDegrees.archimedes_upper_all_m_ge_20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:30:35.905539+00:00
-- url     : https://prove2.me/submissions/a5b24a62-781b-4352-97e0-f0cfe5717391

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (m : Int) (hm : m ≥ 20) :
    2 * (22 : Int) * 22 < 7 * 7 * m := by omega
