-- Prove2me | solution 1 for N4Code.r0_kkkm1m1_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:22.067265+00:00
-- url     : https://prove2.me/submissions/9913cd15-5923-4a80-b349-2b62b397b9f1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left
import Theorems.hex_c1.hex_24.Thm_N4Code_even_add_two_iff
import Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
import Theorems.hex_55.hex_be.Thm_N4Code_linCode_swap23_equiv
import Theorems.hex_93.hex_f6.Thm_N4Code_linCode_m1_transport
import Theorems.hex_e5.hex_af.Thm_N4Code_linCode_eq_of_counts
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1 + k + (k - 1))
    (hsum : (k + 2) + (k - 1) + (k - 1) = n) :
    UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega))
      (linCode (k + 2) (k - 1) (k - 1) hsum) := by
  have hsum1 : (k + 1) + (k - 1) + k = n := by omega
  have hsum2 : (k + 1) + k + (k - 1) = n := by omega
  have hpar2 : SameParity (k + 3) (k - 1) (k - 1) := by
    have h1 : Even (k + 3) ↔ Even (k + 1) := by
      have : k + 3 = (k + 1) + 2 := by omega
      rw [this]
      exact even_add_two_iff (k + 1)
    have h2 : Even (k + 1) ↔ Even (k - 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this]
      exact even_add_two_iff (k - 1)
    simp [SameParity, h1, h2]
  have hpar' : SameParity (k + 1) (k - 1) (k - 1) := by
    have h1 : Even (k + 1) ↔ Even (k + 3) := by
      have : k + 3 = (k + 1) + 2 := by omega
      rw [this]
      exact (even_add_two_iff (k + 1)).symm
    constructor
    · exact h1.trans (hpar2.1.trans hpar2.2)
    · exact hpar2.2.symm
  have hcmp := (linear_compare (k + 2) (k - 1) (k - 1) (by omega : 0 < k + 2)).2.2
    (by omega : k - 1 ≤ k + 2) (by omega : k - 1 ≤ k - 1) hpar'
  have hsum1' : (k + 2 - 1) + (k - 1) + (k - 1 + 1) = n := by omega
  have hdom : UniversalStrictBetter (linCode (k + 2 - 1) (k - 1) (k - 1 + 1) hsum1')
      (linCode (k + 2) (k - 1) (k - 1) hsum) :=
    linCode_m1_transport (by omega : 1 ≤ k + 2) hsum hsum1'
      (hcmp.2 (by omega : k + 2 > (k - 1) + 1))
  have hCast : linCode (k + 2 - 1) (k - 1) (k - 1 + 1) hsum1' = linCode (k + 1) (k - 1) k hsum1 := by
    apply linCode_eq_of_counts
    · omega
    · omega
    · omega
  have hEqC : Equivalent (linCode (k + 2 - 1) (k - 1) (k - 1 + 1) hsum1')
      (linCode (k + 1) (k - 1) k hsum1) := by
    rw [hCast]
    exact equivalent_refl _
  have hEq : Equivalent (linCode (k + 1) (k - 1) k hsum1)
      (linCode (k + 1) k (k - 1) hsum2) :=
    linCode_swap23_equiv hsum1 hsum2
  exact universalStrictBetter_of_equiv_left hEq (universalStrictBetter_of_equiv_left hEqC hdom)
end N4Code
