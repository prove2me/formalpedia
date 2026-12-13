-- Prove2me | solution 1 for Q772.toNat_add_of_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:37.844656+00:00
-- url     : https://prove2.me/submissions/abbc543d-824b-4b4d-91a3-8a3a680b62d8

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of_q809l_oai (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## `frame` and `bound` -/


end Q772
end

theorem solution : type_of% @Q772.toNat_add_of_q809l_oai := @Q772.toNat_add_of_q809l_oai
