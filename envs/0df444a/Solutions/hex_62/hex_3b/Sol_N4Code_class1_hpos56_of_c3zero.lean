-- Prove2me | solution 1 for N4Code.class1_hpos56_of_c3zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:05.60109+00:00
-- url     : https://prove2.me/submissions/472bf4a1-b6b1-4ee0-be2c-c503fccc6f28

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
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (h0 : count C 3 = 0) (hdist : DistinctRows C) :
    2 ≤ count C 5 + count C 6 := by
  by_contra hlt
  have hsumle : count C 5 + count C 6 ≤ 1 := by omega
  have hc3e : Even (count C 3) := by rw [h0]; exact ⟨0, rfl⟩
  have hc5e : Even (count C 5) := hpar53.2 hc3e
  have hc6e : Even (count C 6) := hpar36.1 hc3e
  have hc5z : count C 5 = 0 := by
    rcases hc5e with ⟨k, hk⟩
    omega
  have hc6z : count C 6 = 0 := by
    rcases hc6e with ⟨k, hk⟩
    omega
  have hrow : row0 C = row1 C := row0_eq_row1_of_no_five_six C htypes hc5z hc6z
  have hne : row0 C ≠ row1 C := by
    exact hdist ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  exact hne hrow
end N4Code
