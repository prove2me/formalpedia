-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w32
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:26:00.471245+00:00
-- url     : https://prove2.me/submissions/54123fec-393e-4343-abca-9496dba24edd

import Definitions.hex_8b.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w32
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Mathlib
import Mathlib.Tactic

namespace PinwheelDensity.ExactRange.Cover

theorem _root_.solution :
    btOK certM5D9p5W32 = true  := by
  decide +kernel


end PinwheelDensity.ExactRange.Cover
