-- Prove2me | solution 1 for N4Code.choose_product_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:34.58645+00:00
-- url     : https://prove2.me/submissions/36cf0025-51f5-4f78-8c4c-a0e088239faf

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f9.hex_12.Thm_N4Code_choose_product_inequality_nonneg

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n1 n2 : ℕ) (v1 v2 : ℚ) (a b c d : ℕ)
    (hlt : n1 > n2) (hpos : 0 < n2)
    (hpar : (Even n1 ↔ Even n2))
    (hbound : (n2 : ℚ) / 2 ≥ |v1|) (hord : |v1| > |v2|)
    (ha : (n1 : ℚ) / 2 + v1 = a) (hb : (n2 : ℚ) / 2 + v2 = b)
    (hc : (n1 : ℚ) / 2 + v2 = c) (hd : (n2 : ℚ) / 2 + v1 = d) :
    Nat.choose n1 a * Nat.choose n2 b > Nat.choose n1 c * Nat.choose n2 d := by
  have hn : (n2 : ℚ) < n1 := by exact_mod_cast hlt
  have hmid : (n1 : ℚ) / 2 + (n2 : ℚ) / 2 < n1 := by nlinarith
  by_cases hv1 : 0 ≤ v1
  · have hva : |v1| = v1 := abs_of_nonneg hv1
    have hv1le : v1 ≤ (n2 : ℚ) / 2 := (abs_le.mp hbound).2
    by_cases hv2 : 0 ≤ v2
    · exact choose_product_inequality_nonneg n1 n2 v1 v2 a b c d hlt hpos hpar hbound hord hv1 hv2 ha hb hc hd
    · have hv2' : 0 ≤ -v2 := by linarith
      have hord' : |v1| > |-v2| := by simpa [abs_neg] using hord
      have hb2 : b ≤ n2 := by
        have hle : (b : ℚ) ≤ n2 := by
          have h1' : |v1| ≤ (n2 : ℚ) / 2 := by
            rw [hva]
            exact hv1le
          have h2 : |v2| ≤ (n2 : ℚ) / 2 := le_trans (le_of_lt hord) h1'
          have hv2le : v2 ≤ (n2 : ℚ) / 2 := (abs_le.mp h2).2
          have : (n2 : ℚ) / 2 + (n2 : ℚ) / 2 = n2 := by ring
          nlinarith [hb, hv2le, this]
        exact_mod_cast hle
      have hc1 : c ≤ n1 := by
        have hle : (c : ℚ) ≤ n1 := by
          have h1' : |v1| ≤ (n2 : ℚ) / 2 := by
            rw [hva]
            exact hv1le
          have h2 : |v2| ≤ (n2 : ℚ) / 2 := le_trans (le_of_lt hord) h1'
          have hv2le : v2 ≤ (n2 : ℚ) / 2 := (abs_le.mp h2).2
          nlinarith [hc, hv2le, hmid]
        exact_mod_cast hle
      have hb' : (n2 : ℚ) / 2 + (-v2) = (n2 - b : ℕ) := by
        rw [Nat.cast_sub hb2]
        nlinarith [hb]
      have hc' : (n1 : ℚ) / 2 + (-v2) = (n1 - c : ℕ) := by
        rw [Nat.cast_sub hc1]
        nlinarith [hc]
      have hres := choose_product_inequality_nonneg n1 n2 v1 (-v2) a (n2 - b) (n1 - c) d
        hlt hpos hpar hbound hord' hv1 hv2' ha hb' hc' hd
      rw [Nat.choose_symm hb2, Nat.choose_symm hc1] at hres
      exact hres
  · have hv1' : 0 ≤ -v1 := by linarith
    have hord' : |-v1| > |v2| := by simpa [abs_neg] using hord
    have hbound' : (n2 : ℚ) / 2 ≥ |-v1| := by simpa [abs_neg] using hbound
    have ha' : (n1 : ℚ) / 2 + (-v1) = (n1 - a : ℕ) := by
      have hale : a ≤ n1 := by
        have hle : (a : ℚ) ≤ n1 := by nlinarith [ha, hv1, hmid]
        exact_mod_cast hle
      rw [Nat.cast_sub hale]
      nlinarith [ha]
    have hd' : (n2 : ℚ) / 2 + (-v1) = (n2 - d : ℕ) := by
      have hdle : d ≤ n2 := by
        have hle : (d : ℚ) ≤ n2 := by nlinarith [hd, hv1]
        exact_mod_cast hle
      rw [Nat.cast_sub hdle]
      nlinarith [hd]
    have hnv1 : |v1| = -v1 := by simpa [abs_neg] using (abs_of_nonneg hv1')
    have ha1 : a ≤ n1 := by
      have hle : (a : ℚ) ≤ n1 := by
        have hv1le : v1 ≤ (n2 : ℚ) / 2 := (abs_le.mp hbound).2
        nlinarith [ha, hv1le, hmid]
      exact_mod_cast hle
    have hd2 : d ≤ n2 := by
      have hle : (d : ℚ) ≤ n2 := by
        have hv1le : v1 ≤ (n2 : ℚ) / 2 := (abs_le.mp hbound).2
        have : (n2 : ℚ) / 2 + (n2 : ℚ) / 2 = n2 := by ring
        nlinarith [hd, hv1le, this]
      exact_mod_cast hle
    by_cases hv2 : 0 ≤ v2
    · have hres := choose_product_inequality_nonneg n1 n2 (-v1) v2 (n1 - a) b c (n2 - d)
        hlt hpos hpar hbound' hord' hv1' hv2 ha' hb hc hd'
      rw [Nat.choose_symm ha1, Nat.choose_symm hd2] at hres
      exact hres
    · have hv2' : 0 ≤ -v2 := by linarith
      have hord'' : |-v1| > |-v2| := by simpa [abs_neg] using hord
      have hb2 : b ≤ n2 := by
        have hle : (b : ℚ) ≤ n2 := by
          have h1 : |v1| ≤ (n2 : ℚ) / 2 := by
            have h2 := abs_le.mp hbound
            rw [hnv1]
            linarith [h2.1]
          have h2 : |v2| ≤ (n2 : ℚ) / 2 := le_trans (le_of_lt hord) h1
          have hv2le : v2 ≤ (n2 : ℚ) / 2 := (abs_le.mp h2).2
          have : (n2 : ℚ) / 2 + (n2 : ℚ) / 2 = n2 := by ring
          nlinarith [hb, hv2le, this]
        exact_mod_cast hle
      have hc1 : c ≤ n1 := by
        have hle : (c : ℚ) ≤ n1 := by
          have h1 : |v1| ≤ (n2 : ℚ) / 2 := by
            have h2 := abs_le.mp hbound
            rw [hnv1]
            linarith [h2.1]
          have h2 : |v2| ≤ (n2 : ℚ) / 2 := le_trans (le_of_lt hord) h1
          have hv2le : v2 ≤ (n2 : ℚ) / 2 := (abs_le.mp h2).2
          nlinarith [hc, hv2le, hmid]
        exact_mod_cast hle
      have hb' : (n2 : ℚ) / 2 + (-v2) = (n2 - b : ℕ) := by
        rw [Nat.cast_sub hb2]
        nlinarith [hb]
      have hc' : (n1 : ℚ) / 2 + (-v2) = (n1 - c : ℕ) := by
        rw [Nat.cast_sub hc1]
        nlinarith [hc]
      have hres := choose_product_inequality_nonneg n1 n2 (-v1) (-v2) (n1 - a) (n2 - b) (n1 - c) (n2 - d)
        hlt hpos hpar hbound' hord'' hv1' hv2' ha' hb' hc' hd'
      rw [Nat.choose_symm ha1, Nat.choose_symm hb2, Nat.choose_symm hc1, Nat.choose_symm hd2] at hres
      exact hres
end N4Code
