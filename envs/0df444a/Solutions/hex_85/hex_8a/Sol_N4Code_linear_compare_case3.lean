-- Prove2me | solution 1 for N4Code.linear_compare_case3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:31.337571+00:00
-- url     : https://prove2.me/submissions/2ca78940-3887-4d13-b9a8-a04b7c2681f3

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_11.hex_a7.Thm_N4Code_linAlpha5_zero_of_lt_m
import Theorems.hex_bd.hex_77.Thm_N4Code_lin_cumulative_criterion
import Theorems.hex_6f.hex_42.Thm_N4Code_lin_cumulative_strict
import Theorems.hex_22.hex_73.Thm_N4Code_linAlpha3_pos_at_m
import Theorems.hex_e3.hex_f1.Thm_N4Code_linPsi_eq_sum_diff
import Theorems.hex_64.hex_a2.Thm_N4Code_linPsi_nonneg_of_succ_ge
import Theorems.hex_d3.hex_4b.Thm_N4Code_linPsi_pos_of_succ_gt
import Theorems.hex_6e.hex_1b.Thm_N4Code_lin_alpha3_succ_eq_alpha5_pointwise
import Theorems.hex_81.hex_65.Thm_N4Code_lin_alpha3_succ_ge_alpha5_pointwise
import Theorems.hex_0d.hex_04.Thm_N4Code_lin_m_ge_one_of_case3
import Theorems.hex_22.hex_a0.Thm_N4Code_lin_m_le_n_of_case3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : n3 > 0)
    (h53 : n5 ≤ n3) (h56 : n5 ≤ n6) (hpar : SameParity (n3 - 1) n5 n6) :
    (n3 = n5 + 1 → UniversalEqual (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) ∧
    (n3 > n5 + 1 → UniversalStrictBetter (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) := by
  rcases hpar with ⟨h35, h56'⟩
  have hpar56 : Even (n5 + n6) := Nat.even_add.mpr h56'
  rcases hpar56 with ⟨k, hk⟩
  have hpar56e : Even (n5 + n6) := ⟨k, hk⟩
  have hk2 : n5 + n6 = 2 * k := by
    rw [two_mul]
    exact hk
  have hodd36 : Odd (n3 + n6) := by
    rw [← Nat.not_even_iff_odd]
    intro heven
    have hiff : Even n3 ↔ Even n6 := Nat.even_add.mp heven
    have h31 : Even (n3 - 1) ↔ Even n6 := h35.trans h56'
    have hsame : Even (n3 - 1) ↔ Even n3 := h31.trans hiff.symm
    by_cases hn3e : Even n3
    · have hn31 : Even (n3 - 1) := hsame.mpr hn3e
      rcases hn3e with ⟨a, ha⟩
      rcases hn31 with ⟨b, hb⟩
      omega
    · have hn31 : Even (n3 - 1) := by
        have hn3o : Odd n3 := Nat.not_even_iff_odd.mp hn3e
        rcases hn3o with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        omega
      exact hn3e (hsame.mp hn31)
  rcases hodd36 with ⟨m, hm⟩
  let n := n3 + n5 + n6
  let C : Code n := linearCode n3 n5 n6
  let C' : Code n := replaceColumn C ⟨0, by omega⟩ col5
  have hcol : C ⟨0, by omega⟩ = col3 := by
    simp [C, linearCode]
    omega
  have hcol' : C' ⟨0, by omega⟩ = col5 := by
    simp [C', C, replaceColumn]
  have hsameC : ∀ u : Fin n, u ≠ ⟨0, by omega⟩ → C' u = C u := by
    intro u hu
    simp [C', C, replaceColumn, hu]
  constructor
  · intro heq
    have hΨ : ∀ d ∈ Finset.Icc 1 n, linPsi C ⟨0, by omega⟩ d = 0 := by
      intro d hd
      rw [linPsi_eq_sum_diff C ⟨0, by omega⟩ d (Finset.mem_Icc.mp hd).1]
      apply Finset.sum_eq_zero
      intro i hi
      have hdiff : linAlpha3 C ⟨0, by omega⟩ (i + 1) = linAlpha5 C ⟨0, by omega⟩ i := by
        simpa [C] using (lin_alpha3_succ_eq_alpha5_pointwise (n3 := n3) (n5 := n5) (n6 := n6)
          (d := i) (k := k) (m := m) hn3 hpar56e hk2 hm h56 h53 heq)
      rw [hdiff]
      ring
    exact lin_cumulative_criterion C C' ⟨0, by omega⟩ hcol hcol' hsameC hΨ
  · intro hgt
    have hge : ∀ i : ℕ, i < n → linAlpha3 C ⟨0, by omega⟩ (i + 1) ≥ linAlpha5 C ⟨0, by omega⟩ i := by
      intro i hi
      simpa [C] using (lin_alpha3_succ_ge_alpha5_pointwise (n3 := n3) (n5 := n5) (n6 := n6)
        (d := i) (k := k) (m := m) hn3 hpar56e hk2 hm h56 h53 hgt h35)
    have hΨge : ∀ d ∈ Finset.Icc 1 n, 0 ≤ linPsi C ⟨0, by omega⟩ d := by
      intro d hd
      exact linPsi_nonneg_of_succ_ge C ⟨0, by omega⟩ d (Finset.mem_Icc.mp hd).1
        (fun i hi => hge i (Nat.lt_of_lt_of_le hi (Finset.mem_Icc.mp hd).2))
    have hmpos : 0 < linAlpha3 C ⟨0, by omega⟩ m := by
      simpa [C] using (linAlpha3_pos_at_m (n3 := n3) (n5 := n5) (n6 := n6) (k := k) (m := m)
        hn3 hpar56e hk2 hm h56 h53 hgt)
    have h5zero : linAlpha5 C ⟨0, by omega⟩ (m - 1) = 0 := by
      simpa [C] using (linAlpha5_zero_of_lt_m (n3 := n3) (n5 := n5) (n6 := n6) (d := m - 1) (m := m)
        hn3 hm (by omega : m - 1 < m))
    have hmgt : linAlpha3 C ⟨0, by omega⟩ m > linAlpha5 C ⟨0, by omega⟩ (m - 1) := by
      rw [h5zero]
      exact hmpos
    have hΨpos : ∃ d ∈ Finset.Icc 1 n, 0 < linPsi C ⟨0, by omega⟩ d := by
      refine ⟨m, ?_, ?_⟩
      · have h1 : 1 ≤ m := lin_m_ge_one_of_case3 hgt hm
        have h2 : m ≤ n := lin_m_le_n_of_case3 hm
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      · have h1 : 1 ≤ m := lin_m_ge_one_of_case3 hgt hm
        have hmm : m - 1 + 1 = m := Nat.sub_add_cancel h1
        have hmm1 : m - 1 < m := Nat.sub_lt (by omega : 0 < m) (by decide : 0 < 1)
        have hmn : m ≤ n := by simpa [n] using (lin_m_le_n_of_case3 hm)
        exact linPsi_pos_of_succ_gt C ⟨0, by omega⟩ m (lin_m_ge_one_of_case3 hgt hm) (m - 1) hmm1
          (by simpa [hmm] using hmgt)
          (fun i hi => hge i (Nat.lt_of_lt_of_le hi hmn))
    exact lin_cumulative_strict C C' ⟨0, by omega⟩ hcol hcol' hsameC hΨge hΨpos
end N4Code
