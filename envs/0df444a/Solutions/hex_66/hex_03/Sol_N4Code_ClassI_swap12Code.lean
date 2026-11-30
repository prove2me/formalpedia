-- Prove2me | solution 1 for N4Code.ClassI_swap12Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:09.416853+00:00
-- url     : https://prove2.me/submissions/dbcc7231-8425-4f8c-b7ea-5d3307dae3ad

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_1d.hex_0a.Thm_N4Code_count_swap12Code
import Theorems.hex_6e.hex_c9.Thm_N4Code_count_swap12Code_one
import Theorems.hex_56.hex_51.Thm_N4Code_count_swap12Code_five
import Theorems.hex_8c.hex_c1.Thm_N4Code_count_swap12Code_six
import Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : ClassI C) : ClassI (swap12Code C) := by
  unfold ClassI
  rcases h with ⟨hodd1, hpar, htotal⟩
  have htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6 := by
    intro u
    exact types_1356_of_totalCounts C htotal u
  have hc1 : count (swap12Code C) 1 = count C 1 := count_swap12Code_one C htypes
  have hc3 : count (swap12Code C) 3 = count C 5 := count_swap12Code C htypes
  have hc5 : count (swap12Code C) 5 = count C 3 := count_swap12Code_five C htypes
  have hc6 : count (swap12Code C) 6 = count C 6 := count_swap12Code_six C htypes
  refine ⟨?_, ?_, ?_⟩
  · simpa [hc1] using hodd1
  · rcases hpar with hEven | hOdd
    · left
      exact ⟨by simpa [hc3] using hEven.2.1, by simpa [hc5] using hEven.1, by simpa [hc6] using hEven.2.2⟩
    · right
      exact ⟨by simpa [hc3] using hOdd.2.1, by simpa [hc5] using hOdd.1, by simpa [hc6] using hOdd.2.2⟩
  · unfold totalCounts
    simp [hc1, hc3, hc5, hc6]
    have htot : count C 1 + count C 3 + count C 5 + count C 6 = n := by
      simp [totalCounts] at htotal
      omega
    omega
end N4Code
