-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D7b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:10:20.15115+00:00
-- url     : https://prove2.me/submissions/21b10cdb-9722-4c45-b322-12f28905f3b2

import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_85.hex_77.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D7b_c0
import Theorems.hex_99.hex_86.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D7b_c1
import Theorems.hex_bd.hex_b8.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D7b_c2
import Theorems.hex_dc.hex_b8.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D7b_c3
import Theorems.hex_f8.hex_8e.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D7b_c4
import Theorems.hex_4d.hex_9e.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D7b_c5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover

def topHoles_m5D7b : List Region :=
  [[(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 15, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 10, false⟩), (⟨1, 15, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨1, 10, true⟩, ⟨1, 5, false⟩), (⟨1, 15, true⟩, ⟨1, 14, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨1, 10, true⟩, ⟨1, 5, false⟩), (⟨1, 14, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 14, true⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨1, 10, true⟩, ⟨1, 5, false⟩), (⟨1, 14, true⟩, ⟨1, 5, false⟩), (⟨1, 14, false⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 20, false⟩)],
  [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨1, 10, true⟩, ⟨1, 5, false⟩), (⟨1, 14, true⟩, ⟨1, 5, false⟩), (⟨1, 14, false⟩, ⟨1, 5, false⟩), (⟨1, 20, true⟩, ⟨1, 5, false⟩)]]

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 13, 15, false⟩
    [(⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by
  refine chunk_sound _ (.leaf [16] []) (by decide +kernel) topHoles_m5D7b ?_
    (.split 4 1 15 false (.hole 0) (.split 3 1 10 false (.hole 1) (.split 4 1 14 false (.hole 2) (.split 5 1 14 true (.hole 3) (.split 6 1 20 false (.hole 4) (.hole 5))))))
    _ (by decide +kernel)
  intro H hH
  simp only [topHoles_m5D7b, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cover_m5D7b_c0, cover_m5D7b_c1, cover_m5D7b_c2, cover_m5D7b_c3, cover_m5D7b_c4, cover_m5D7b_c5]
