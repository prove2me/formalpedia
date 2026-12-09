-- Prove2me | solution 1 for SignedBrouwerCore.cert_taylor_q5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:40:11.199231+00:00
-- url     : https://prove2.me/submissions/ce70ead9-8a92-42d6-b84e-77f45e57e092

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution  : taylorCheck 5  126  21  105  210 = true := rfl
