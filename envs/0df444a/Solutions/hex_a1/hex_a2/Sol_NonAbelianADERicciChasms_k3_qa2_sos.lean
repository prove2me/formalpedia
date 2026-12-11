-- Prove2me | solution 1 for NonAbelianADERicciChasms.k3_qa2_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:49:17.283068+00:00
-- url     : https://prove2.me/submissions/9e3b9091-c2f0-4858-a60a-a66c756dfb31

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (x1 x2 x3 : Int) :
    k3_qa2 x1 x2 x3 =
      16 * ((x1 - x3) * (x1 - x3))
      + 4 * ((x1 - x2) * (x1 - x2))
      + 4 * ((x3 - x2) * (x3 - x2))
      + 18 * (x2 * x2) := by
  unfold k3_qa2
  grind
