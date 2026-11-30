-- Prove2me | solution 1 for N4Code.Y5_iff_weights_c3one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:41:38.736712+00:00
-- url     : https://prove2.me/submissions/8a5eb9dd-be79-4f7c-990b-2b8fde442b9c

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_50.hex_af.Thm_N4Code_Y5_iff_col1
import Theorems.hex_b2.hex_c8.Thm_N4Code_dRow0_of_type1356
import Theorems.hex_1b.hex_0b.Thm_N4Code_dRow1_of_type1356
import Theorems.hex_53.hex_a0.Thm_N4Code_dRow2_of_type1356
import Theorems.hex_68.hex_87.Thm_N4Code_dRow3_of_type1356
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) :
    Y5 C t y ↔ y t = true ∧
      Y5WeightCondC3one C (w_i C 3 y) (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := by
  have hw3le : w_i C 3 y ≤ 1 := by
    exact le_trans (w_i_le_count C 3 y) (by rw [h3])
  have hw1le : w_i C 1 y ≤ count C 1 := w_i_le_count C 1 y
  have hw5le : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
  have hw6le : w_i C 6 y ≤ count C 6 := w_i_le_count C 6 y
  have hd0 : dRow C 0 y = w_i C 1 y + w_i C 3 y + w_i C 5 y + w_i C 6 y :=
    dRow0_of_type1356 C htypes y
  have hd1 : dRow C 1 y = w_i C 1 y + w_i C 3 y + (count C 5 - w_i C 5 y) +
      (count C 6 - w_i C 6 y) := dRow1_of_type1356 C htypes y
  have hd2' : dRow C 2 y = w_i C 1 y + (1 - w_i C 3 y) + w_i C 5 y +
      (count C 6 - w_i C 6 y) := by
    rw [dRow2_of_type1356 C htypes y, h3]
  have hd3 : dRow C 3 y = (count C 1 - w_i C 1 y) + (1 - w_i C 3 y) +
      (count C 5 - w_i C 5 y) + w_i C 6 y := by
    rw [dRow3_of_type1356 C htypes y, h3]
  rw [Y5_iff_col1 C t y hcol]
  constructor
  · intro h
    rcases h with ⟨hyt, hmin, hd2⟩
    have hd0ge : dRow C 3 y + 2 ≤ dRow C 0 y := (le_min_iff.mp hmin).1
    have hd1ge : dRow C 3 y + 2 ≤ dRow C 1 y := (le_min_iff.mp hmin).2
    have hcond1 : w_i C 1 y + w_i C 5 y + (count C 6 - w_i C 6 y) =
        (count C 1 - w_i C 1 y) + (count C 5 - w_i C 5 y) + w_i C 6 y + 1 := by
      have hd2d3 : dRow C 2 y = dRow C 3 y + 1 := hd2
      rw [hd2', hd3] at hd2d3
      omega
    have hcond2 : count C 6 + 3 ≤ 2 * (w_i C 3 y + w_i C 6 y) := by
      have hd0ge' : w_i C 1 y + w_i C 3 y + w_i C 5 y + w_i C 6 y ≥
          (count C 1 - w_i C 1 y) + (1 - w_i C 3 y) + (count C 5 - w_i C 5 y) +
            w_i C 6 y + 2 := by
        have h := hd0ge
        rw [hd3, hd0] at h
        exact h
      have hdirect : count C 6 + 2 ≤ 2 * (w_i C 3 y + w_i C 6 y) := by
        have hZ1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 : ℤ) - w_i C 6 y) =
            ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) +
              (w_i C 6 y : ℤ) + 1 := by exact_mod_cast hcond1
        have hZ2 : (w_i C 1 y : ℤ) + (w_i C 3 y : ℤ) + (w_i C 5 y : ℤ) + (w_i C 6 y : ℤ) ≥
            ((count C 1 : ℤ) - w_i C 1 y) + (1 - w_i C 3 y) + ((count C 5 : ℤ) - w_i C 5 y) +
              (w_i C 6 y : ℤ) + 2 := by exact_mod_cast hd0ge'
        have hZ : (count C 6 : ℤ) + 2 ≤ 2 * ((w_i C 3 y : ℤ) + w_i C 6 y) := by omega
        exact_mod_cast hZ
      have hodd3 : Odd (count C 3) := by rw [h3]; exact ⟨0, rfl⟩
      have hodd6 : Odd (count C 6) := by
        rw [← Nat.not_even_iff_odd]
        intro he6
        have hodd3' : ¬ Even (count C 3) := (Nat.not_even_iff_odd.mpr hodd3)
        exact hodd3' (hpar36.mpr he6)
      rcases hodd6 with ⟨k, hk⟩
      have hk' : count C 6 = 2 * k + 1 := by omega
      have hE : Even (2 * (w_i C 3 y + w_i C 6 y)) := ⟨w_i C 3 y + w_i C 6 y, by omega⟩
      rcases hE with ⟨a, ha⟩
      have h2a : 2 * k + 3 ≤ 2 * a := by
        rw [hk', ha] at hdirect
        omega
      have hage : k + 2 ≤ a := by omega
      rw [hk', ha]
      omega
    have hcond3 : 2 * w_i C 5 y + 3 ≤ 2 * w_i C 3 y + count C 5 := by
      have hd1ge' : w_i C 1 y + w_i C 3 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) ≥
          (count C 1 - w_i C 1 y) + (1 - w_i C 3 y) + (count C 5 - w_i C 5 y) +
            w_i C 6 y + 2 := by
        have h := hd1ge
        rw [hd3, hd1] at h
        exact h
      have hZ1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 : ℤ) - w_i C 6 y) =
          ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) +
            (w_i C 6 y : ℤ) + 1 := by exact_mod_cast hcond1
      have hZ2 : (w_i C 1 y : ℤ) + (w_i C 3 y : ℤ) + ((count C 5 : ℤ) - w_i C 5 y) +
            ((count C 6 : ℤ) - w_i C 6 y) ≥
          ((count C 1 : ℤ) - w_i C 1 y) + (1 - w_i C 3 y) + ((count C 5 : ℤ) - w_i C 5 y) +
            (w_i C 6 y : ℤ) + 2 := by
        have hz : (w_i C 1 y : ℤ) + (w_i C 3 y : ℤ) +
              ((count C 5 - w_i C 5 y : ℕ) : ℤ) + ((count C 6 - w_i C 6 y : ℕ) : ℤ) ≥
            ((count C 1 - w_i C 1 y : ℕ) : ℤ) + ((1 - w_i C 3 y : ℕ) : ℤ) +
              ((count C 5 - w_i C 5 y : ℕ) : ℤ) + (w_i C 6 y : ℤ) + 2 := by
          exact_mod_cast hd1ge'
        rw [Nat.cast_sub hw5le, Nat.cast_sub hw6le, Nat.cast_sub hw1le, Nat.cast_sub hw3le] at hz
        exact hz
      have hZ : 2 * (w_i C 5 y : ℤ) + 2 ≤ 2 * (w_i C 3 y : ℤ) + (count C 5 : ℤ) := by omega
      have hodd3' : Odd (count C 3) := by rw [h3]; exact ⟨0, rfl⟩
      have hodd5 : Odd (count C 5) := by
        rw [← Nat.not_even_iff_odd]
        intro he5
        have hodd3'' : ¬ Even (count C 3) := (Nat.not_even_iff_odd.mpr hodd3')
        exact hodd3'' (hpar53.mp he5)
      rcases hodd5 with ⟨k, hk⟩
      have hk' : count C 5 = 2 * k + 1 := by omega
      have hZ' : 2 * (w_i C 5 y : ℤ) + 3 ≤ 2 * (w_i C 3 y : ℤ) + (count C 5 : ℤ) := by
        rw [hk'] at hZ
        omega
      exact_mod_cast hZ'
    exact ⟨hyt, hw3le, hcond1, hcond2, hcond3⟩
  · intro h
    rcases h with ⟨hyt, hcond⟩
    rcases hcond with ⟨hw3le, hcond1, hcond2, hcond3⟩
    refine ⟨hyt, ?_, ?_⟩
    · have hge0 : dRow C 3 y + 2 ≤ dRow C 0 y := by
        rw [hd3, hd0]
        have hZ1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 : ℤ) - w_i C 6 y) =
            ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) +
              (w_i C 6 y : ℤ) + 1 := by exact_mod_cast hcond1
        have hZ2 : (count C 6 : ℤ) + 3 ≤ 2 * ((w_i C 3 y : ℤ) + w_i C 6 y) := by
          exact_mod_cast hcond2
        have hZ : (w_i C 1 y : ℤ) + (w_i C 3 y : ℤ) + (w_i C 5 y : ℤ) + (w_i C 6 y : ℤ) ≥
            ((count C 1 : ℤ) - w_i C 1 y) + (1 - w_i C 3 y) + ((count C 5 : ℤ) - w_i C 5 y) +
              (w_i C 6 y : ℤ) + 2 := by omega
        exact_mod_cast hZ
      have hge1 : dRow C 3 y + 2 ≤ dRow C 1 y := by
        rw [hd3, hd1]
        have hZ1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 : ℤ) - w_i C 6 y) =
            ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) +
              (w_i C 6 y : ℤ) + 1 := by exact_mod_cast hcond1
        have hZ2 : 2 * (w_i C 5 y : ℤ) + 3 ≤ 2 * (w_i C 3 y : ℤ) + (count C 5 : ℤ) := by
          exact_mod_cast hcond3
        have hZ : (w_i C 1 y : ℤ) + (w_i C 3 y : ℤ) + ((count C 5 : ℤ) - w_i C 5 y) +
              ((count C 6 : ℤ) - w_i C 6 y) ≥
            ((count C 1 : ℤ) - w_i C 1 y) + (1 - w_i C 3 y) + ((count C 5 : ℤ) - w_i C 5 y) +
              (w_i C 6 y : ℤ) + 2 := by omega
        exact_mod_cast hZ
      exact le_min hge0 hge1
    · rw [hd2', hd3]
      have hZ1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 : ℤ) - w_i C 6 y) =
          ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) +
            (w_i C 6 y : ℤ) + 1 := by exact_mod_cast hcond1
      have hZ : (w_i C 1 y : ℤ) + (1 - w_i C 3 y) + (w_i C 5 y : ℤ) +
            ((count C 6 : ℤ) - w_i C 6 y) =
          ((count C 1 : ℤ) - w_i C 1 y) + (1 - w_i C 3 y) + ((count C 5 : ℤ) - w_i C 5 y) +
            (w_i C 6 y : ℤ) + 1 := by omega
      exact_mod_cast hZ
end N4Code
