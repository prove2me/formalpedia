-- Prove2me | solution 1 for N4Code.class1_psi_pos_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:20.970923+00:00
-- url     : https://prove2.me/submissions/e0e923f8-5895-459b-8f92-393b8a252944

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_27.hex_d1.Thm_N4Code_alpha3_cumulative_eq_threshold_AB
import Theorems.hex_46.hex_ac.Thm_N4Code_class1_alpha5_sum_zero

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
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (h0 : count C 3 = 0) (hpos56 : 2 ≤ count C 5 + count C 6) :
    Psi C t n > 0 := by
  have hn : 1 ≤ n := by
    have h1' : 1 ≤ count C 1 := by rw [h1]
    have hle : count C 1 ≤ n := by
      calc
        count C 1 ≤ ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
          exact Finset.single_le_sum (by intro i _; exact Nat.zero_le _) (by simp)
        _ = n := htotal
    omega
  have h5 : (∑ i ∈ Finset.Icc 0 (n - 1), alpha5 C t i) = 0 := by
    exact class1_alpha5_sum_zero C t n hn htypes h1 hcol hpar35 hpar36 hpar53 h35 h36 htotal h0
  have hAB := alpha3_cumulative_eq_threshold_AB C t n htypes h1 hcol
  have hα3pos : 1 ≤ ∑ i ∈ Finset.Icc 1 n, alpha3 C t i := by
    let T : ℕ → ℕ → ℕ → ℕ := fun w3 w5 w6 =>
      Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 * Nat.choose (count C 6) w6
    by_cases hb : 2 ≤ count C 6
    · -- branch B word at (0, |5|/2, |6|/2+1)
      have hc5e : Even (count C 5) := (hpar53).2 (by rw [h0]; exact ⟨0, rfl⟩)
      have hc6e : Even (count C 6) := (hpar36).1 (by rw [h0]; exact ⟨0, rfl⟩)
      rcases hc5e with ⟨k5, hk5⟩
      rcases hc6e with ⟨k6, hk6⟩
      have hdiv5 : count C 5 / 2 = k5 := by
        have hk5' : count C 5 = 2 * k5 := by omega
        rw [hk5', Nat.mul_div_right k5 (by decide : 0 < 2)]
      have hdiv6 : count C 6 / 2 = k6 := by
        have hk6' : count C 6 = 2 * k6 := by omega
        rw [hk6', Nat.mul_div_right k6 (by decide : 0 < 2)]
      have hnsum : n = 1 + count C 5 + count C 6 := by
        calc
          n = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := htotal.symm
          _ = 1 + count C 5 + count C 6 := by
            simp [h1, h0]
            omega
      have hcond : (Y3WeightCondA C 0 (count C 5 / 2) (count C 6 / 2 + 1) ∨
            Y3WeightCondB C 0 (count C 5 / 2) (count C 6 / 2 + 1)) ∧
          dRow2Le C 0 (count C 5 / 2) (count C 6 / 2 + 1) n := by
        constructor
        · right
          unfold Y3WeightCondB
          constructor <;> omega
        · unfold dRow2Le
          omega
      have hpos : 0 < Nat.choose (count C 3) 0 * Nat.choose (count C 5) (count C 5 / 2) *
          Nat.choose (count C 6) (count C 6 / 2 + 1) := by
        have hc5 : 0 < Nat.choose (count C 5) (count C 5 / 2) :=
          Nat.choose_pos (by omega : count C 5 / 2 ≤ count C 5)
        have hc6 : 0 < Nat.choose (count C 6) (count C 6 / 2 + 1) :=
          Nat.choose_pos (by
            have hk6' : count C 6 = 2 * k6 := by omega
            omega)
        exact Nat.mul_pos (Nat.mul_pos (by rw [h0]; norm_num) hc5) hc6
      let f : ℕ → ℕ → ℕ → ℕ := fun w3 w5 w6 =>
        if (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
            dRow2Le C w3 w5 w6 n then T w3 w5 w6 else 0
      have hval : f 0 (count C 5 / 2) (count C 6 / 2 + 1) ≥ 1 := by
        dsimp [f]
        rw [if_pos hcond]
        exact hpos
      have hmem3 : (0 : ℕ) ∈ Finset.Icc 0 (count C 3) := by simp
      have hmem5 : count C 5 / 2 ∈ Finset.Icc 0 (count C 5) := by
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_self _ _⟩
      have hmem6 : count C 6 / 2 + 1 ∈ Finset.Icc 0 (count C 6) := by
        have hk6' : count C 6 = 2 * k6 := by omega
        apply Finset.mem_Icc.mpr
        constructor
        · exact Nat.zero_le _
        · rw [hk6']
          omega
      have h6 : (∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 (count C 5 / 2) w6) ≥ 1 := by
        calc
          (∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 (count C 5 / 2) w6)
              ≥ f 0 (count C 5 / 2) (count C 6 / 2 + 1) :=
            Finset.single_le_sum (s := Finset.Icc 0 (count C 6))
              (f := fun w6 => f 0 (count C 5 / 2) w6)
              (by intro w6 _; exact Nat.zero_le _) hmem6
          _ ≥ 1 := hval
      have h5' : (∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6) ≥ 1 := by
        calc
          (∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6)
              ≥ ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 (count C 5 / 2) w6 :=
            Finset.single_le_sum (s := Finset.Icc 0 (count C 5))
              (f := fun w5 => ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6)
              (by intro w5 _; exact Nat.zero_le _) hmem5
          _ ≥ 1 := h6
      have hge' : (∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6) ≥ 1 := by
        calc
          (∑ w3 ∈ Finset.Icc 0 (count C 3),
              ∑ w5 ∈ Finset.Icc 0 (count C 5),
                ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6)
              ≥ ∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6 :=
            Finset.single_le_sum (s := Finset.Icc 0 (count C 3))
              (f := fun w3 => ∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6)
              (by intro w3 _; exact Nat.zero_le _) hmem3
          _ ≥ 1 := h5'
      rw [hAB]
      exact hge'
    · -- branch A word at (0, 0, 0)
      have hb0 : count C 6 = 0 := by
        have h6e : Even (count C 6) := (hpar36).1 (by rw [h0]; exact ⟨0, rfl⟩)
        rcases h6e with ⟨k, hk⟩
        have : count C 6 ≤ 1 := by omega
        omega
      have hcond : (Y3WeightCondA C 0 0 0 ∨ Y3WeightCondB C 0 0 0) ∧
          dRow2Le C 0 0 0 n := by
        constructor
        · left
          unfold Y3WeightCondA
          constructor <;> omega
        · unfold dRow2Le
          omega
      have hpos : 0 < Nat.choose (count C 3) 0 * Nat.choose (count C 5) 0 *
          Nat.choose (count C 6) 0 := by
        norm_num
      let f : ℕ → ℕ → ℕ → ℕ := fun w3 w5 w6 =>
        if (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
            dRow2Le C w3 w5 w6 n then T w3 w5 w6 else 0
      have hval : f 0 0 0 ≥ 1 := by
        dsimp [f]
        rw [if_pos hcond]
        exact hpos
      have hmem3 : (0 : ℕ) ∈ Finset.Icc 0 (count C 3) := by simp
      have hmem5 : (0 : ℕ) ∈ Finset.Icc 0 (count C 5) := by simp
      have hmem6 : (0 : ℕ) ∈ Finset.Icc 0 (count C 6) := by simp
      have h6 : (∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 0 w6) ≥ 1 := by
        calc
          (∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 0 w6) ≥ f 0 0 0 :=
            Finset.single_le_sum (s := Finset.Icc 0 (count C 6))
              (f := fun w6 => f 0 0 w6)
              (by intro w6 _; exact Nat.zero_le _) hmem6
          _ ≥ 1 := hval
      have h5' : (∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6) ≥ 1 := by
        calc
          (∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6)
              ≥ ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 0 w6 :=
            Finset.single_le_sum (s := Finset.Icc 0 (count C 5))
              (f := fun w5 => ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6)
              (by intro w5 _; exact Nat.zero_le _) hmem5
          _ ≥ 1 := h6
      have hge' : (∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6) ≥ 1 := by
        calc
          (∑ w3 ∈ Finset.Icc 0 (count C 3),
              ∑ w5 ∈ Finset.Icc 0 (count C 5),
                ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6)
              ≥ ∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6 :=
            Finset.single_le_sum (s := Finset.Icc 0 (count C 3))
              (f := fun w3 => ∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6)
              (by intro w3 _; exact Nat.zero_le _) hmem3
          _ ≥ 1 := h5'
      rw [hAB]
      exact hge'
  have hchain : (∑ i ∈ Finset.Icc 0 (n - 1), alpha5 C t i) <
      ∑ i ∈ Finset.Icc 1 n, alpha3 C t i := by
    rw [h5]
    exact lt_of_lt_of_le (by norm_num : 0 < 1) hα3pos
  unfold Psi
  exact sub_pos.mpr (by exact_mod_cast hchain)
end N4Code
