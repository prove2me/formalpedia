-- Prove2me | solution 1 for Q789.SealErr.Wrote.rwN_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:16:26.314356+00:00
-- url     : https://prove2.me/submissions/02b8030e-4027-407b-a987-0427ce4e494a

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000
import Theorems.hex_f5.hex_4d.Thm_Arm64Ct_rwN_wrote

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

theorem Wrote.rwN_q853x_oai {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n :=
  Arm64Ct.rwN_wrote h hx

/-! ## Readable loads -/

/-! ## Instructions -/

/-! ## Frame slots -/

end Q789.SealErr
end

theorem solution : type_of% @Q789.SealErr.Wrote.rwN_q853x_oai := @Q789.SealErr.Wrote.rwN_q853x_oai
