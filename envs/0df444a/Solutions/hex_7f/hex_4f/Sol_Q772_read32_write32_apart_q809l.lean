-- Prove2me | solution 1 for Q772.read32_write32_apart_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:52.652463+00:00
-- url     : https://prove2.me/submissions/ef9d2f0e-6110-40ba-8bb0-9b3b165ea905

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_7d.hex_77.Thm_Q772_read8_write32_off_q809l

section
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

/-! ## `frame` and `bound` -/


theorem read32_write32_apart_q809l_oai (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
    (m.write32 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off_q809l m a y v hy) x h

end Q772
end

theorem solution : type_of% @Q772.read32_write32_apart_q809l_oai := @Q772.read32_write32_apart_q809l_oai
