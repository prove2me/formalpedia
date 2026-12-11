-- Prove2me | solution 1 for YMGlueballRatio.noncube_cluster_ten_floor_wide_slab
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:23:49.919945+00:00
-- url     : https://prove2.me/submissions/b8f10671-156c-4aaf-89f4-861b2d6578c6

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution (st y0 y1 : Nat) (hst : st >= 6)
    (hy0 : 4 * y0 >= st) (hy1 : 4 * y1 >= st) : st + y0 + y1 >= 10 := by omega
