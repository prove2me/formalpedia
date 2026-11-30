-- Prove2me | solution 1 for N4Code.class1_one_col5_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:21:05.05305+00:00
-- url     : https://prove2.me/submissions/4a49533d-447a-4757-a5e8-4b7137194074

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_7b.hex_d8.Thm_N4Code_rowPermute_swap12_col5
import Theorems.hex_6b.hex_b3.Thm_N4Code_rowPermute_swap12_col3
import Theorems.hex_d7.hex_01.Thm_N4Code_rowPermute_swap12_col6
import Theorems.hex_b7.hex_11.Thm_N4Code_rowPermute_swap12_col1
import Theorems.hex_78.hex_b9.Thm_N4Code_Equivalent_swap12Code
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_1d.hex_0a.Thm_N4Code_count_swap12Code
import Theorems.hex_6e.hex_c9.Thm_N4Code_count_swap12Code_one
import Theorems.hex_56.hex_51.Thm_N4Code_count_swap12Code_five
import Theorems.hex_8c.hex_c1.Thm_N4Code_count_swap12Code_six
import Theorems.hex_80.hex_75.Thm_N4Code_class1_one_col3_strict
import Theorems.hex_15.hex_9f.Thm_N4Code_class1_one_col3_strict_eq
import Theorems.hex_de.hex_03.Thm_N4Code_class1_one_col3_strict_zero
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_37.hex_96.Thm_N4Code_universalStrictBetter_of_equivalent


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (_hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (h5min : ¬ (count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6))
    (h56 : count C 5 ≤ count C 6) (hpos56 : 2 ≤ count C 5 + count C 6) :
    UniversalStrictBetter (replaceColumn C t col5) C := by
  let Cs : Code n := swap12Code C
  have hEq : Equivalent C Cs := Equivalent_swap12Code C
  have htypes' : ∀ u : Fin n, colVal (Cs u) = 1 ∨ colVal (Cs u) = 3 ∨
      colVal (Cs u) = 5 ∨ colVal (Cs u) = 6 := by
    intro u
    rcases htypes u with h1' | h3' | h5' | h6'
    · have hc : C u = col1 := (colVal_eq_one_iff_col1 (C u)).1 h1'
      exact Or.inl (by simp [Cs, swap12Code, hc, rowPermute_swap12_col1, colVal_col1])
    · have hc : C u = col3 := (colVal_eq_three_iff_col3 (C u)).1 h3'
      exact Or.inr (Or.inr (Or.inl (by simp [Cs, swap12Code, hc, rowPermute_swap12_col3, colVal_col5])))
    · have hc : C u = col5 := (colVal_eq_five_iff_col5 (C u)).1 h5'
      exact Or.inr (Or.inl (by simp [Cs, swap12Code, hc, rowPermute_swap12_col5, colVal_col3]))
    · have hc : C u = col6 := (colVal_eq_six_iff_col6 (C u)).1 h6'
      exact Or.inr (Or.inr (Or.inr (by simp [Cs, swap12Code, hc, rowPermute_swap12_col6, colVal_col6])))
  have hc1' : count Cs 1 = 1 := by
    rw [count_swap12Code_one C htypes, h1]
  have hcol' : Cs t = col1 := by
    simp [Cs, swap12Code, hcol, rowPermute_swap12_col1]
  have hc3' : count Cs 3 = count C 5 := count_swap12Code C htypes
  have hc5' : count Cs 5 = count C 3 := count_swap12Code_five C htypes
  have hc6' : count Cs 6 = count C 6 := count_swap12Code_six C htypes
  have hpar35' : Even (count Cs 5) ↔ Even (count Cs 6) := by
    rw [hc5', hc6']
    exact hpar53.symm.trans hpar35
  have hpar36' : Even (count Cs 3) ↔ Even (count Cs 6) := by
    rw [hc3', hc6']
    exact hpar35
  have hpar53' : Even (count Cs 5) ↔ Even (count Cs 3) := by
    rw [hc5', hc3']
    exact hpar53.symm
  have hnot35 : ¬ count C 3 ≤ count C 5 := by
    intro h35c
    by_cases h36c : count C 3 ≤ count C 6
    · exact h5min ⟨h35c, h36c⟩
    · have h63 : count C 6 < count C 3 := Nat.lt_of_not_ge h36c
      have h53 : count C 5 < count C 3 := lt_of_le_of_lt h56 h63
      omega
  have h35' : count Cs 3 ≤ count Cs 5 := by
    rw [hc3', hc5']
    omega
  have h36' : count Cs 3 ≤ count Cs 6 := by
    rw [hc3', hc6']
    exact h56
  have htotal' : totalCounts Cs {1, 3, 5, 6} = n := by
    unfold totalCounts
    calc
      (∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count Cs i)
          = 1 + count C 5 + count C 3 + count C 6 := by
        simp [hc1', hc3', hc5', hc6', Finset.sum_insert]
        omega
      _ = n := by
        have hsum : count C 1 + count C 3 + count C 5 + count C 6 = n := by
          calc
            count C 1 + count C 3 + count C 5 + count C 6
                = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
                  simp [Finset.sum_insert]
                  omega
            _ = n := htotal
        omega
  have hEq' : ∀ s' : Column,
      Equivalent (replaceColumn C t s') (replaceColumn Cs t (rowPermute swap12 s')) := by
    intro s'
    refine ⟨swap12, Equiv.refl (Fin n), (fun _ => false), ?_⟩
    intro u
    by_cases hu : u = t
    · subst u
      simp [replaceColumn, Cs]
    · simp [replaceColumn, hu, Cs, swap12Code]
  have hEq5 : Equivalent (replaceColumn C t col5) (replaceColumn Cs t col3) := by
    simpa [rowPermute_swap12_col5] using (hEq' col5)
  by_cases hz : count Cs 3 = 0
  · -- |3|̃ = 0
    have hpos56' : 2 ≤ count Cs 5 + count Cs 6 := by
      rw [hc5', hc6']
      omega
    have hdom : UniversalStrictBetter (replaceColumn Cs t col3) Cs :=
      class1_one_col3_strict_zero Cs t htypes' hc1' hcol' hpar35' hpar36' hpar53' h35' h36' htotal' hz hpos56'
    exact universalStrictBetter_of_equivalent
      (replaceColumn C t col5) (replaceColumn Cs t col3) C Cs
      hEq5 hEq hdom
  · -- |3|̃ > 0
    have hpos' : 0 < count Cs 3 := by omega
    by_cases heq : count Cs 3 = count Cs 6
    · have hdom : UniversalStrictBetter (replaceColumn Cs t col3) Cs :=
        class1_one_col3_strict_eq Cs t htypes' hc1' hcol' hpar35' hpar36' hpar53' h35' h36' htotal' hpos' heq
      exact universalStrictBetter_of_equivalent
        (replaceColumn C t col5) (replaceColumn Cs t col3) C Cs
        hEq5 hEq hdom
    · have hlt : count Cs 3 < count Cs 6 := by omega
      have hdom : UniversalStrictBetter (replaceColumn Cs t col3) Cs :=
        class1_one_col3_strict Cs t htypes' hc1' hcol' hpar35' hpar36' hpar53' h35' h36' htotal' hpos' hlt
      exact universalStrictBetter_of_equivalent
        (replaceColumn C t col5) (replaceColumn Cs t col3) C Cs
        hEq5 hEq hdom
end N4Code
