-- Prove2me | solution 1 for N4Code.count_eq_zero_of_not_type1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:57:08.191443+00:00
-- url     : https://prove2.me/submissions/66a8cb8b-a965-4e31-b335-4fbcfa034c63

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_5e.hex_82.Thm_N4Code_count_pos_iff_exists


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6) {i : ℕ}
    (h1 : i ≠ 1) (h3 : i ≠ 3) (h5 : i ≠ 5) (h6 : i ≠ 6) :
    count C i = 0 := by
  by_contra hc
  have hpos : 0 < count C i := Nat.pos_of_ne_zero hc
  rcases (count_pos_iff_exists C i).1 hpos with ⟨t, ht⟩
  have htype : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 6 := by
    simpa [ht] using htypes t
  rcases htype with hi1 | hi3 | hi5 | hi6
  · exact h1 hi1
  · exact h3 hi3
  · exact h5 hi5
  · exact h6 hi6
end N4Code
