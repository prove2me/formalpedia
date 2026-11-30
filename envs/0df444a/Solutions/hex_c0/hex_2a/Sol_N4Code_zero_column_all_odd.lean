-- Prove2me | solution 1 for N4Code.zero_column_all_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:23.797859+00:00
-- url     : https://prove2.me/submissions/5a8382fd-074a-475f-9823-997201ff288a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_72.hex_f0.Thm_N4Code_count_replace_0_eq
import Theorems.hex_3f.hex_ea.Thm_N4Code_count_replace_0_self
import Theorems.hex_58.hex_fc.Thm_N4Code_isLinear_replace_0
import Theorems.hex_ca.hex_10.Thm_N4Code_c0_counts_perm
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_ea.hex_78.Thm_N4Code_count_replace_0_nonzero
import Theorems.hex_e8.hex_a2.Thm_N4Code_sum_counts_eq_n
import Theorems.hex_6c.hex_14.Thm_N4Code_zero_column


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {D : Code n} (hlin : IsLinear D) (h1 : count D 0 = 1)
    (t : Fin n) (ht : D t = col0)
    (hC0 : ∃ C0 : Code n, Equivalent D C0 ∧ count C0 0 + count C0 5 + count C0 6 = n ∧
      Odd (count C0 5) ∧ Odd (count C0 6)) :
    ∃ D' : Code n, IsLinear D' ∧ count D' 0 = 0 ∧ UniversalEqual D' D ∧
      (Odd (count D' 3) ∧ Odd (count D' 5) ∧ Odd (count D' 6)) := by
  rcases hC0 with ⟨C0, hEqC0, hcnt, h5odd, h6odd⟩
  have hlinC0 : IsLinear C0 := by
    -- C0 has only types 0,5,6: counts sum to n
    constructor
    · intro u
      have hmem : u ∈ (Finset.univ.filter fun t : Fin n => colVal (C0 t) = colVal (C0 u)) := by
        simp
      have hpos : 0 < count C0 (colVal (C0 u)) := by
        have hcard : 1 ≤ (Finset.univ.filter fun t : Fin n => colVal (C0 t) = colVal (C0 u)).card :=
          Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u, hmem⟩)
        rw [count_eq_card]
        exact hcard
      -- if colVal (C0 u) ∉ {0,5,6}, its count is 0 — contradiction
      by_cases hrest : colVal (C0 u) = 0 ∨ colVal (C0 u) = 5 ∨ colVal (C0 u) = 6
      · rcases hrest with h0 | h5 | h6
        · exact Or.inl h0
        · exact Or.inr (Or.inr (Or.inl h5))
        · exact Or.inr (Or.inr (Or.inr h6))
      · exfalso
        have hrest' : count C0 (colVal (C0 u)) = 0 := by
          -- sum over Icc 0 15 collapses to 0,5,6
          have hsumAll := sum_counts_eq_n C0
          have hS : ({0, 5, 6} : Finset ℕ) ⊆ Finset.Icc 0 15 := by
            intro x hx
            simp at hx ⊢
            omega
          have hsumS : (∑ i ∈ ({0, 5, 6} : Finset ℕ), count C0 i) = n := by
            simp [Finset.sum_insert]
            omega
          have hcomp : (∑ i ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ), count C0 i) = 0 := by
            have hsplit : (∑ i ∈ Finset.Icc 0 15, count C0 i) =
                (∑ i ∈ ({0, 5, 6} : Finset ℕ), count C0 i) +
                  ∑ i ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ), count C0 i := by
              rw [← Finset.sum_sdiff hS]
              rw [add_comm]
            omega
          have hle : count C0 (colVal (C0 u)) ≤
              ∑ i ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ), count C0 i := by
            have hi : colVal (C0 u) ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ) := by
              rw [Finset.mem_sdiff]
              constructor
              · simp [Finset.mem_Icc, colVal_le_15 (C0 u)]
              · intro hiS
                simp at hiS
                exact hrest hiS
            exact Finset.single_le_sum (by intro j _; exact Nat.zero_le _) hi
          omega
        omega
    · -- at least two positive: |5|,|6| are odd hence positive
      right; right
      constructor
      · rcases h5odd with ⟨a, ha⟩
        have : 0 < count C0 5 := by
          rw [ha]
          omega
        exact this
      · rcases h6odd with ⟨a, ha⟩
        have : 0 < count C0 6 := by
          rw [ha]
          omega
        exact this
  have h3zero : count C0 3 = 0 := by
    -- |3|_C0 = 0: from the C0-form sum
    have hsumC0 : (∑ i ∈ ({0, 5, 6} : Finset ℕ), count C0 i) = n := by
      simp [Finset.sum_insert]
      omega
    have hsumAll := sum_counts_eq_n C0
    have hz2 : (∑ i ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ), count C0 i) = 0 := by
      have hsplit : (∑ i ∈ Finset.Icc 0 15, count C0 i) =
          (∑ i ∈ ({0, 5, 6} : Finset ℕ), count C0 i) +
            ∑ i ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ), count C0 i := by
        have hS : ({0, 5, 6} : Finset ℕ) ⊆ Finset.Icc 0 15 := by
          intro x hx
          simp at hx ⊢
          omega
        rw [← Finset.sum_sdiff hS]
        omega
      omega
    have hle : count C0 3 ≤
        ∑ i ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ), count C0 i := by
      have hi : 3 ∈ Finset.Icc 0 15 \ ({0, 5, 6} : Finset ℕ) := by
        rw [Finset.mem_sdiff]
        constructor
        · simp [Finset.mem_Icc]
        · simp
      exact Finset.single_le_sum (by intro j _; exact Nat.zero_le _) hi
    omega
  rcases c0_counts_perm hlin hlinC0 hEqC0 h3zero h5odd h6odd with hperm | hperm | hperm
  · -- count D 3 = 0: add a 3
    rcases hperm with ⟨h3z, h5o, h6o⟩
    let D' : Code n := replaceColumn D t col3
    have hlin' : IsLinear D' := isLinear_replace_0 D hlin t ht col3 (Or.inl (by decide : colVal col3 = 3))
    have hcnt' : count D' 0 = 0 := by
      rw [count_replace_0_nonzero D t col3 ht (by decide : col3 ≠ col0)]
      omega
    have hEq : UniversalEqual D' D :=
      zero_column D t ht ⟨C0, hEqC0, hcnt, h5odd, h6odd⟩ col3
    have hodd3 : Odd (count D' 3) := by
      have hself := count_replace_0_self D t col3 ht (by decide : colVal col3 ≠ 0)
      have hcv : colVal col3 = 3 := by decide
      rw [hcv] at hself
      have hc : count D' 3 = count D 3 + 1 := by simpa [D', hcv] using hself
      rw [hc, h3z]
      norm_num
    have hodd5 : Odd (count D' 5) := by
      have hc : count D' 5 = count D 5 := by
        have heq := count_replace_0_eq D t col3 ht (by omega : 5 ≠ 0) (by omega : 5 ≠ 3)
        simpa [D'] using heq
      rw [hc]
      exact h5o
    have hodd6 : Odd (count D' 6) := by
      have hc : count D' 6 = count D 6 := by
        have heq := count_replace_0_eq D t col3 ht (by omega : 6 ≠ 0) (by omega : 6 ≠ 3)
        simpa [D'] using heq
      rw [hc]
      exact h6o
    exact ⟨D', hlin', hcnt', hEq, ⟨hodd3, hodd5, hodd6⟩⟩
  · -- count D 5 = 0: add a 5
    rcases hperm with ⟨h5z, h3o, h6o⟩
    let D' : Code n := replaceColumn D t col5
    have hlin' : IsLinear D' := isLinear_replace_0 D hlin t ht col5 (Or.inr (Or.inl (by decide : colVal col5 = 5)))
    have hcnt' : count D' 0 = 0 := by
      rw [count_replace_0_nonzero D t col5 ht (by decide : col5 ≠ col0)]
      omega
    have hEq : UniversalEqual D' D :=
      zero_column D t ht ⟨C0, hEqC0, hcnt, h5odd, h6odd⟩ col5
    have hodd5 : Odd (count D' 5) := by
      have hself := count_replace_0_self D t col5 ht (by decide : colVal col5 ≠ 0)
      have hcv : colVal col5 = 5 := by decide
      rw [hcv] at hself
      have hc : count D' 5 = count D 5 + 1 := by simpa [D', hcv] using hself
      rw [hc, h5z]
      norm_num
    have hodd3 : Odd (count D' 3) := by
      have hc : count D' 3 = count D 3 := by
        have heq := count_replace_0_eq D t col5 ht (by omega : 3 ≠ 0) (by omega : 3 ≠ 5)
        simpa [D'] using heq
      rw [hc]
      exact h3o
    have hodd6 : Odd (count D' 6) := by
      have hc : count D' 6 = count D 6 := by
        have heq := count_replace_0_eq D t col5 ht (by omega : 6 ≠ 0) (by omega : 6 ≠ 5)
        simpa [D'] using heq
      rw [hc]
      exact h6o
    exact ⟨D', hlin', hcnt', hEq, ⟨hodd3, hodd5, hodd6⟩⟩
  · -- count D 6 = 0: add a 6
    rcases hperm with ⟨h6z, h3o, h5o⟩
    let D' : Code n := replaceColumn D t col6
    have hlin' : IsLinear D' := isLinear_replace_0 D hlin t ht col6 (Or.inr (Or.inr (by decide : colVal col6 = 6)))
    have hcnt' : count D' 0 = 0 := by
      rw [count_replace_0_nonzero D t col6 ht (by decide : col6 ≠ col0)]
      omega
    have hEq : UniversalEqual D' D :=
      zero_column D t ht ⟨C0, hEqC0, hcnt, h5odd, h6odd⟩ col6
    have hodd6 : Odd (count D' 6) := by
      have hself := count_replace_0_self D t col6 ht (by decide : colVal col6 ≠ 0)
      have hcv : colVal col6 = 6 := by decide
      rw [hcv] at hself
      have hc : count D' 6 = count D 6 + 1 := by simpa [D', hcv] using hself
      rw [hc, h6z]
      norm_num
    have hodd3 : Odd (count D' 3) := by
      have hc : count D' 3 = count D 3 := by
        have heq := count_replace_0_eq D t col6 ht (by omega : 3 ≠ 0) (by omega : 3 ≠ 6)
        simpa [D'] using heq
      rw [hc]
      exact h3o
    have hodd5 : Odd (count D' 5) := by
      have hc : count D' 5 = count D 5 := by
        have heq := count_replace_0_eq D t col6 ht (by omega : 5 ≠ 0) (by omega : 5 ≠ 6)
        simpa [D'] using heq
      rw [hc]
      exact h5o
    exact ⟨D', hlin', hcnt', hEq, ⟨hodd3, hodd5, hodd6⟩⟩
end N4Code
