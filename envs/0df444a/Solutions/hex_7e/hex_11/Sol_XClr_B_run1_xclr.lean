-- Prove2me | solution 1 for XClr.B.run1_xclr
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T16:50:45.706126+00:00
-- url     : https://prove2.me/submissions/67edab56-7406-4524-b09c-320f8202defb

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000

section
-- module Solutions.XClr.B1K4
/-! # One kernel evaluation of the prefix (about 12 s per 78-step run): `run1` -/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

set_option maxHeartbeats 4000000 in
theorem run1_xclr_oai : run 78 (st k1) = Mst k1 := rfl

end XClr.B
end

theorem solution : type_of% @XClr.B.run1_xclr_oai := @XClr.B.run1_xclr_oai
