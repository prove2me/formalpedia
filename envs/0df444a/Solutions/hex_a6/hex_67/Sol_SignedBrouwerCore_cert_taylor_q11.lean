-- Prove2me | solution 1 for SignedBrouwerCore.cert_taylor_q11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:40:55.679483+00:00
-- url     : https://prove2.me/submissions/868c1ca6-1bf6-4a8b-b033-339fda71be28

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution : taylorCheck 11 1332 111 1221 6105 = true := rfl
