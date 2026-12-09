-- Prove2me | solution 1 for Airr_8HWV0M.ym91_counts_and_hundred_billion_gain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:24:06.761469+00:00
-- url     : https://prove2.me/submissions/f56f33e0-cf1f-4791-a5d1-892980c6eb07

import Definitions.hex_fb.hex_f4.Def_MesonDispersionCerts_8HWV0M

open Airr_8HWV0M

theorem solution :
    (ieq table1.length 10 && ieq table2.length 6 && ieq table3.length 8 &&
     ieq 150000 150000 &&
     ilt 550000000000 552828326947 &&
     ilt 200000000000000 209103575871253) = true := rfl
