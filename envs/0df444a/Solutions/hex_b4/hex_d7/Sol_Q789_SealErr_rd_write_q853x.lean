-- Prove2me | solution 1 for Q789.SealErr.rd_write_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:12:16.52788+00:00
-- url     : https://prove2.me/submissions/5bd62418-2e3b-453a-9b5e-11e8eba91de0

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q853X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem rd_write_q853x_oai (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

/-! ## Readable loads -/

/-! ## Instructions -/

/-! ## Frame slots -/

end Q789.SealErr
end

theorem solution : type_of% @Q789.SealErr.rd_write_q853x_oai := @Q789.SealErr.rd_write_q853x_oai
