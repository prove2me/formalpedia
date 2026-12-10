-- Prove2me | solution 2 for RechtReHigherDegrees.archimedes_upper_all_m_ge_20
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:32:12.120126+00:00
-- url     : https://prove2.me/submissions/4fac31f8-111c-4b2e-b217-67d3399b222d

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (m : Int) (hm : m ≥ 20) :
    2 * (22 : Int) * 22 < 7 * 7 * m := by omega
