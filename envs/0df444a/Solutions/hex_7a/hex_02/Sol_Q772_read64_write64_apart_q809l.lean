-- Prove2me | solution 1 for Q772.read64_write64_apart_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:55.591186+00:00
-- url     : https://prove2.me/submissions/e9cdbc92-ec96-4948-8609-46bb10dc5b9c

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l

section
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


theorem read64_write64_apart_q809l_oai (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr_q809l (P := fun y => Off y a 8) (fun y hy => read8_write64_off_q809l m a y v hy) x h

end Q772
end

theorem solution : type_of% @Q772.read64_write64_apart_q809l_oai := @Q772.read64_write64_apart_q809l_oai
