-- Prove2me | solution 1 for N4Code.alpha5_c3zero_le_eq5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:48.196682+00:00
-- url     : https://prove2.me/submissions/9ff1731e-9745-4056-b28c-3bf047df995c

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_0c.hex_0d.Thm_N4Code_alpha5_c3zero_eq_sum
import Theorems.hex_42.hex_79.Thm_N4Code_Y5WeightCond_c3zero_inner_le

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (_hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (_hodd1 : Odd (count C 1)) :
    alpha5 C t ((n - 1) / 2) ≤
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if count C 6 + 2 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
              Nat.choose (count C 6) w6
          else 0 := by
  rw [alpha5_c3zero_eq_sum C t htypes hcol h3 htotal]
  let s1 : Finset ℕ := Finset.Icc 1 (count C 1)
  let s5 : Finset ℕ := Finset.Icc 0 (count C 5)
  let s6 : Finset ℕ := Finset.Icc 0 (count C 6)
  calc
    (∑ w1 ∈ s1, ∑ w5 ∈ s5, ∑ w6 ∈ s6,
        if Y5WeightCondC3zero C w1 w5 w6 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
            Nat.choose (count C 6) w6
        else 0)
        ≤ ∑ w1 ∈ s1, ∑ w6 ∈ s6,
            if count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
                Nat.choose (count C 6) w6
            else 0 := by
      apply Finset.sum_le_sum
      intro w1 hw1
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro w6 hw6
      have hw1pos : 1 ≤ w1 := (Finset.mem_Icc.mp hw1).1
      have hw1le : w1 ≤ count C 1 := (Finset.mem_Icc.mp hw1).2
      have hw6le : w6 ≤ count C 6 := (Finset.mem_Icc.mp hw6).2
      have hin := Y5WeightCond_c3zero_inner_le C w1 w6 hpar36 h3 hw1pos hw1le hw6le
      have hfac : (∑ w5 ∈ s5, if Y5WeightCondC3zero C w1 w5 w6 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
              Nat.choose (count C 6) w6
            else 0) =
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 6) w6 *
            (∑ w5 ∈ s5, if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) := by
        calc
          (∑ w5 ∈ s5, if Y5WeightCondC3zero C w1 w5 w6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
              else 0)
              = ∑ w5 ∈ s5, (Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 6) w6) *
                  (if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) := by
                apply Finset.sum_congr rfl
                intro w5 hw5
                by_cases hc : Y5WeightCondC3zero C w1 w5 w6
                · rw [if_pos hc, if_pos hc]
                  ring
                · rw [if_neg hc, if_neg hc]
                  simp
          _ = Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 6) w6 *
                (∑ w5 ∈ s5, if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) := by
                rw [Finset.mul_sum]
      calc
        (∑ w5 ∈ s5, if Y5WeightCondC3zero C w1 w5 w6 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
              Nat.choose (count C 6) w6
            else 0)
            = Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 6) w6 *
                (∑ w5 ∈ s5, if Y5WeightCondC3zero C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) := hfac
        _ ≤ Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 6) w6 *
              (if count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 then
                Nat.choose (count C 5) (count C 5 / 2)
               else 0) := by
              exact Nat.mul_le_mul_left (Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 6) w6) hin
        _ = if count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 then
                Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
                  Nat.choose (count C 6) w6
              else 0 := by
              by_cases hc : count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6
              · rw [if_pos hc, if_pos hc]
                ring
              · rw [if_neg hc, if_neg hc]
                simp
    _ = ∑ w1 ∈ s1, ∑ w6 ∈ s6,
            if count C 6 + 2 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
                Nat.choose (count C 6) w6
            else 0 := by
      -- reindex w1 ↦ |1| − w1 + 1 (an involution on Icc 1 |1|)
      apply Finset.sum_bij (fun w1 _ => count C 1 - w1 + 1)
      · intro w1 hw1
        have hw1pos : 1 ≤ w1 := (Finset.mem_Icc.mp hw1).1
        have hw1le : w1 ≤ count C 1 := (Finset.mem_Icc.mp hw1).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h
        have ha2 : a ≤ count C 1 := (Finset.mem_Icc.mp ha).2
        have hb2 : b ≤ count C 1 := (Finset.mem_Icc.mp hb).2
        omega
      · intro b hb
        refine ⟨count C 1 - b + 1, ?_, ?_⟩
        · have hb2 : b ≤ count C 1 := (Finset.mem_Icc.mp hb).2
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          have hb2 : b ≤ count C 1 := (Finset.mem_Icc.mp hb).2
          omega
      · intro w1 hw1
        apply Finset.sum_congr rfl
        intro w6 hw6
        have hw1pos : 1 ≤ w1 := (Finset.mem_Icc.mp hw1).1
        have hw1le : w1 ≤ count C 1 := (Finset.mem_Icc.mp hw1).2
        have hchoose : Nat.choose (count C 1 - 1) (count C 1 - w1) =
            Nat.choose (count C 1 - 1) (w1 - 1) := by
          have hk : w1 - 1 ≤ count C 1 - 1 := by omega
          have hsym := Nat.choose_symm hk
          have harg : (count C 1 - 1) - (w1 - 1) = count C 1 - w1 := by omega
          simpa [harg] using hsym
        by_cases hc : count C 6 + 2 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6
        · rw [if_pos hc, if_pos hc]
          have harg' : (count C 1 - w1 + 1) - 1 = count C 1 - w1 := by omega
          rw [harg', hchoose]
        · rw [if_neg hc, if_neg hc]
end N4Code
