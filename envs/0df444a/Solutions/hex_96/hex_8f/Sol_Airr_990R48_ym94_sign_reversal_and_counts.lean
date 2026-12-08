-- Prove2me | solution 1 for Airr_990R48.ym94_sign_reversal_and_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:06:51.881397+00:00
-- url     : https://prove2.me/submissions/642e2946-ebc4-48fa-9441-7a27000aa6d9

import Definitions.hex_68.hex_e6.Def_OffDiagonalFlavorCerts_990R48

open Airr_990R48

theorem solution :
    (ieq table1.length 10 && ieq table2.length 6 && ieq table3.length 8 &&
     ilt 0 (34482) && ilt (-30827) 0 &&
     ilt 0 (3712) && ilt (-5965) 0 &&
     ilt 1000000 (1030032)) = true := rfl
