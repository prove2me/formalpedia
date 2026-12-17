-- Prove2me | solution 1 for Q789.code_of_loaded_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:16:30.659318+00:00
-- url     : https://prove2.me/submissions/b86cedb4-3006-48dd-8f14-7a8f54ac597e

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000
import Theorems.hex_22.hex_9e.Thm_ChachaPolyCt_Inst_code_of_imageLoaded

section
-- module Solutions.Q853X.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

/-! ## Instruction fetch from `ImageLoaded` -/

theorem code_of_loaded_q853x_oai {s : State} (h : ImageLoaded s) : Code s.mem :=
  ChachaPolyCt.Inst.code_of_imageLoaded h

end Q789
end

theorem solution : type_of% @Q789.code_of_loaded_q853x_oai := @Q789.code_of_loaded_q853x_oai
