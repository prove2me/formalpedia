-- Prove2me | solution 1 for RechtReHigherDegrees.archimedes_lower_all_m_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:30:37.224982+00:00
-- url     : https://prove2.me/submissions/7c9cf188-c5c6-491c-a843-755b3e010f77

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (m : Int) (hm : m ≥ 5) :
    (22 : Int) * 22 < 2 * 7 * 7 * m := by omega
