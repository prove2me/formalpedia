-- Prove2me | solution 1 for Q772.read64_write32_apart_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:54.588205+00:00
-- url     : https://prove2.me/submissions/2280f7c7-d2fe-45d6-b163-3fcef408025a

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_7d.hex_77.Thm_Q772_read8_write32_off_q809l

section
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


theorem read64_write32_apart_q809l_oai (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr_q809l (P := fun y => Off y a 4) (fun y hy => read8_write32_off_q809l m a y v hy) x h

end Q772
end

theorem solution : type_of% @Q772.read64_write32_apart_q809l_oai := @Q772.read64_write32_apart_q809l_oai
