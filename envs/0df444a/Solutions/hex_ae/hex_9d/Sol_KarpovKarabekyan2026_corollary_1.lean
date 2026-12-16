-- Prove2me | solution 1 for KarpovKarabekyan2026.corollary_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T09:17:27.950041+00:00
-- url     : https://prove2.me/submissions/c898c4f0-d774-496c-ad72-c06cbcae055f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_eb.hex_bc.Thm_KarpovKarabekyan2026_gcd_dvd_of_attainable
import Theorems.hex_3b.hex_e3.Thm_KarpovKarabekyan2026_gcd_dvd_iff_of_odd
import Theorems.hex_45.hex_23.Thm_KarpovKarabekyan2026_attainable_of_even
import Theorems.hex_fa.hex_2a.Thm_KarpovKarabekyan2026_attainable_of_odd_entry
import Theorems.hex_c0.hex_79.Thm_KarpovKarabekyan2026_theorem_1
import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open KarpovKarabekyan2026 in
theorem solution (n : ℕ) (hn : 2 ≤ n) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hm : 2 ≤ L.sum) :
    Attainable n L ↔ listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  refine ⟨gcd_dvd_of_attainable, fun hd => ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · exact attainable_of_even n he hn L hpos
  · have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := ho; omega
    rcases (gcd_dvd_iff_of_odd n ho L hpos).mp hd with hodd | ⟨hev, hI⟩
    · exact attainable_of_odd_entry n ho hn3 L hpos hm hodd
    · have hL : L ≠ [] := by rintro rfl; simp at hm
      exact theorem_1 L hL hpos hev hI n ho hn3
