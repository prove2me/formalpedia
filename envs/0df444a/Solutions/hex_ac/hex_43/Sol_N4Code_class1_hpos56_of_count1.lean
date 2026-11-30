-- Prove2me | solution 1 for N4Code.class1_hpos56_of_count1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:03.529243+00:00
-- url     : https://prove2.me/submissions/66a372a7-e369-4a49-a0d5-9b4d7b674c6a

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_69.hex_9d.Thm_N4Code_row0_eq_row1_of_no_five_six

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (h56 : count C 5 ≤ count C 6) (hdist : DistinctRows C) :
    2 ≤ count C 5 + count C 6 := by
  by_contra hlt
  have hsumle : count C 5 + count C 6 ≤ 1 := by omega
  have hc5z : count C 5 = 0 := by omega
  have hc6e : Even (count C 6) := (hpar35.1) (by rw [hc5z]; exact ⟨0, rfl⟩)
  have hc6z : count C 6 = 0 := by
    rcases hc6e with ⟨k, hk⟩
    omega
  have hrow : row0 C = row1 C := row0_eq_row1_of_no_five_six C htypes hc5z hc6z
  have hne : row0 C ≠ row1 C := by
    exact hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  exact hne hrow
end N4Code
