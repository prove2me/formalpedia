-- Prove2me | solution 1 for Q789.SealErr.aligned_of_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:08:00.186493+00:00
-- url     : https://prove2.me/submissions/9592b758-8d85-47de-9aea-89d72c557725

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

/-! ## Readable loads -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

/-! ## Frame slots -/

theorem aligned_of_q853x_oai (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 0xf#64 == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

end Q789.SealErr
end

theorem solution : type_of% @Q789.SealErr.aligned_of_q853x_oai := @Q789.SealErr.aligned_of_q853x_oai
