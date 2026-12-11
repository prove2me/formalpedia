-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.cert_c02_asymmetric_ch2_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:27:16.741526+00:00
-- url     : https://prove2.me/submissions/8d561621-ecc1-4021-991a-26e3919ce3ee

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution :
    Q3_factored (707 * 707) 865 854 875 90 154 < 0 /\
    0 < Q3_factored (708 * 708) 865 854 875 90 154 /\
    0 < Q3_factored (859 * 859) 865 854 875 90 154 /\
    Q3_factored (860 * 860) 865 854 875 90 154 < 0 /\
    Q3_factored (1063 * 1063) 865 854 875 90 154 < 0 /\
    0 < Q3_factored (1064 * 1064) 865 854 875 90 154 := by
  decide
