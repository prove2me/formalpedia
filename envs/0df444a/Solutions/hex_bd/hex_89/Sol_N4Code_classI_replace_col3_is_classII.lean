-- Prove2me | solution 1 for N4Code.classI_replace_col3_is_classII
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:00.479934+00:00
-- url     : https://prove2.me/submissions/75ed22aa-a0c7-42cc-9f0d-fbb6ed5aa31d

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (h : ClassI C)
    (hge3 : 3 ≤ count C 1) (ht : C t = col1) :
    ClassII (replaceColumn C t col3) := by
  rcases h with ⟨hodd1, hpar, htotal⟩
  let C1 : Code n := replaceColumn C t col3
  have hc1_1 : count C1 1 = count C 1 - 1 := by
    simpa [C1] using count_replace_dec C t col3 1 (by rw [ht]; decide) (by decide)
  have hc1_3 : count C1 3 = count C 3 + 1 := by
    simpa [C1] using count_replace_inc C t col3 3 (by rw [ht]; decide) (by decide)
  have hc1_5 : count C1 5 = count C 5 := by
    simpa [C1] using count_replace_eq C t col3 5 (by rw [ht]; decide) (by decide)
  have hc1_6 : count C1 6 = count C 6 := by
    simpa [C1] using count_replace_eq C t col3 6 (by rw [ht]; decide) (by decide)
  have hpos1 : 0 < count C1 1 := by
    rcases hodd1 with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      rw [hk] at hge3
      omega
    rw [hc1_1, hk]
    omega
  have htotC1 : totalCounts C1 {1, 3, 5, 6} = n := by
    rw [totalCounts]
    simp [Finset.sum_insert]
    rw [hc1_1, hc1_3, hc1_5, hc1_6]
    rw [totalCounts] at htotal
    simp [Finset.sum_insert] at htotal
    omega
  constructor
  · exact hpos1
  · constructor
    · exact htotC1
    · rcases hpar with hEven | hOdd
      · right
        constructor
        · rcases hodd1 with ⟨k, hk⟩
          rw [hc1_1, hk]
          exact ⟨k, by omega⟩
        · constructor
          · rcases hEven.1 with ⟨a, ha⟩
            rw [hc1_3, ha]
            exact ⟨a, by omega⟩
          · constructor
            · rw [hc1_5]; exact hEven.2.1
            · rw [hc1_6]; exact hEven.2.2
      · left
        constructor
        · rcases hodd1 with ⟨k, hk⟩
          rw [hc1_1, hk]
          exact ⟨k, by omega⟩
        · constructor
          · rcases hOdd.1 with ⟨a, ha⟩
            rw [hc1_3, ha]
            exact ⟨a + 1, by omega⟩
          · constructor
            · rw [hc1_5]; exact hOdd.2.1
            · rw [hc1_6]; exact hOdd.2.2
end N4Code
