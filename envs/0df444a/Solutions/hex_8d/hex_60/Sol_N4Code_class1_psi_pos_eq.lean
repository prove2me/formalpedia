-- Prove2me | solution 1 for N4Code.class1_psi_pos_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:13:17.125162+00:00
-- url     : https://prove2.me/submissions/cd74fd03-b886-4dcc-8cd9-fec77d2bfb3b

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_32.hex_43.Thm_N4Code_alpha5_cumulative_eq_threshold
import Theorems.hex_da.hex_46.Thm_N4Code_alpha5_threshold_eq_W5Sum
import Theorems.hex_27.hex_d1.Thm_N4Code_alpha3_cumulative_eq_threshold_AB
import Theorems.hex_fc.hex_5b.Thm_N4Code_alpha3_threshold_eq_W3Sum
import Theorems.hex_b0.hex_a7.Thm_N4Code_W3Sum_eq_W3primeSum
import Theorems.hex_c6.hex_4d.Thm_N4Code_W5Sum_le_W3primeSum
import Theorems.hex_23.hex_60.Thm_N4Code_W3primeSum_le_W3primeSumWide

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
    (hpos : 0 < count C 3) (heq : count C 3 = count C 6)
    (hd : count C 3 + 1 ≤ d) :
    Psi C t d > 0 := by
  let T : ℕ → ℕ → ℕ → ℕ := fun w3 w5 w6 =>
    Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 * Nat.choose (count C 6) w6
  let Bsum : ℕ :=
    ∑ w3 ∈ Finset.Icc 0 (count C 3),
      ∑ w5 ∈ Finset.Icc 0 (count C 5),
        ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0
  have hAword_cond : Y3WeightCondA C 0 0 (count C 6) := by
    unfold Y3WeightCondA
    clear hpar35 hpar36 hpar53 htotal
    constructor <;> omega
  have hAword_notB : ¬ Y3WeightCondB C 0 0 (count C 6) := by
    unfold Y3WeightCondB
    clear hpar35 hpar36 hpar53 htotal
    intro h
    rcases h with ⟨h1', _, _⟩
    omega
  have hAword_d : dRow2Le C 0 0 (count C 6) d := by
    unfold dRow2Le
    clear hpar35 hpar36 hpar53 htotal
    omega
  have hcond : (Y3WeightCondA C 0 0 (count C 6) ∧ ¬ Y3WeightCondB C 0 0 (count C 6)) ∧
      dRow2Le C 0 0 (count C 6) d := ⟨⟨hAword_cond, hAword_notB⟩, hAword_d⟩
  have hT1 : T 0 0 (count C 6) = 1 := by
    simp [T, heq]
  have hpoint : ∀ w3 w5 w6,
      (if (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
          dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0) =
        (if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0) +
          (if (Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
              dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0) := by
    intro w3 w5 w6
    by_cases hAB : (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
        dRow2Le C w3 w5 w6 d
    · rcases hAB with ⟨hAB', hd'⟩
      rcases hAB' with hA' | hB'
      · -- A holds
        by_cases hB' : Y3WeightCondB C w3 w5 w6
        · have hABc : (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
              dRow2Le C w3 w5 w6 d := ⟨Or.inl hA', hd'⟩
          have hBc : Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d := ⟨hB', hd'⟩
          have hAc : ¬ ((Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
              dRow2Le C w3 w5 w6 d) := by
            rintro ⟨hA, hd'⟩
            rcases hA with ⟨hA', hnb⟩
            exact hnb hB'
          rw [if_pos hABc, if_pos hBc, if_neg hAc]
          simp
        · have hABc : (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
              dRow2Le C w3 w5 w6 d := ⟨Or.inl hA', hd'⟩
          have hAc : (Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
              dRow2Le C w3 w5 w6 d := ⟨⟨hA', hB'⟩, hd'⟩
          have hBf : ¬ (Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d) := by
            rintro ⟨hb, _⟩
            exact hB' hb
          rw [if_pos hABc, if_neg hBf, if_pos hAc]
          simp
      · -- B holds
        have hABc : (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
            dRow2Le C w3 w5 w6 d := ⟨Or.inr hB', hd'⟩
        have hBc : Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d := ⟨hB', hd'⟩
        have hAc : ¬ ((Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
            dRow2Le C w3 w5 w6 d) := by
          rintro ⟨hA, hd'⟩
          rcases hA with ⟨hA', hnb⟩
          exact hnb hB'
        rw [if_pos hABc, if_pos hBc, if_neg hAc]
        simp
    · -- neither (A∨B)∧D
      have hBf : ¬ (Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d) := by
        rintro ⟨hb, hd'⟩
        exact hAB ⟨Or.inr hb, hd'⟩
      have hAf : ¬ ((Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
          dRow2Le C w3 w5 w6 d) := by
        rintro ⟨hA, hd'⟩
        exact hAB ⟨Or.inl hA.1, hd'⟩
      rw [if_neg hAB, if_neg hBf, if_neg hAf]
  have hsplit : (∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
                dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0) =
      Bsum + (∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if (Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
       dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0) := by
    unfold Bsum
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w3 hw3
    apply Finset.sum_congr rfl; intro w5 hw5
    apply Finset.sum_congr rfl; intro w6 hw6
    exact hpoint w3 w5 w6
  have hApos : 1 ≤ (∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if (Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
                dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0) := by
    let f : ℕ → ℕ → ℕ → ℕ := fun w3 w5 w6 =>
      if (Y3WeightCondA C w3 w5 w6 ∧ ¬ Y3WeightCondB C w3 w5 w6) ∧
          dRow2Le C w3 w5 w6 d then T w3 w5 w6 else 0
    have hmem3 : (0 : ℕ) ∈ Finset.Icc 0 (count C 3) := by simp
    have hmem5 : (0 : ℕ) ∈ Finset.Icc 0 (count C 5) := by simp
    have hmem6 : (count C 6) ∈ Finset.Icc 0 (count C 6) := by simp
    have hval : f 0 0 (count C 6) = 1 := by
      dsimp [f]
      rw [if_pos hcond, hT1]
    have h6 : (∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 0 w6) ≥ 1 := by
      calc
        (∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 0 w6) ≥ f 0 0 (count C 6) :=
          Finset.single_le_sum (s := Finset.Icc 0 (count C 6))
            (f := fun w6 => f 0 0 w6)
            (by intro w6 _; exact Nat.zero_le _) hmem6
        _ = 1 := hval
    have h5 : (∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6) ≥ 1 := by
      calc
        (∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6)
            ≥ ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 0 w6 :=
          Finset.single_le_sum (s := Finset.Icc 0 (count C 5))
            (f := fun w5 => ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6)
            (by intro w5 _; exact Nat.zero_le _) hmem5
        _ ≥ 1 := h6
    calc
      (∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6)
          ≥ ∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f 0 w5 w6 :=
        Finset.single_le_sum (s := Finset.Icc 0 (count C 3))
          (f := fun w3 => ∑ w5 ∈ Finset.Icc 0 (count C 5), ∑ w6 ∈ Finset.Icc 0 (count C 6), f w3 w5 w6)
          (by intro w3 _; exact Nat.zero_le _) hmem3
      _ ≥ 1 := h5
  have hAB := alpha3_cumulative_eq_threshold_AB C t d htypes h1 hcol
  have hge : (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥ Bsum + 1 := by
    rw [hAB, hsplit]
    omega
  have hB : Bsum = W3Sum C d := by
    unfold Bsum
    exact (alpha3_threshold_eq_W3Sum C d hpar53 h35 htotal h1)
  have h5 : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) = W5Sum C d := by
    rw [alpha5_cumulative_eq_threshold C t d (by omega : 1 ≤ d) htypes h1 hcol]
    exact alpha5_threshold_eq_W5Sum C d (by omega : 1 ≤ d) hpar35 hpar36 htotal h1 h35
  have hW5le : W5Sum C d ≤ Bsum := by
    calc
      W5Sum C d ≤ W3primeSum C d := W5Sum_le_W3primeSum C d hpar36 h36 hpos
      _ ≤ W3primeSumWide C d := W3primeSum_le_W3primeSumWide C d hpar36 h36
      _ = W3Sum C d := (W3Sum_eq_W3primeSum C d hpar36 hpar35 hpar53 h36 h35).symm
      _ = Bsum := hB.symm
  have hchain : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) + 1 ≤
      ∑ i ∈ Finset.Icc 1 d, alpha3 C t i := by
    rw [h5]
    exact le_trans (Nat.add_le_add_right hW5le 1) hge
  unfold Psi
  exact sub_pos.mpr (by exact_mod_cast hchain)
end N4Code
