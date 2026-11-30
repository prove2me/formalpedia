-- Prove2me | solution 1 for N4Code.r1_mid_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:22.977285+00:00
-- url     : https://prove2.me/submissions/a52f325e-ae88-42ff-8942-dc81ca63dc65

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left
import Theorems.hex_c1.hex_24.Thm_N4Code_even_add_two_iff
import Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
import Theorems.hex_55.hex_be.Thm_N4Code_linCode_swap23_equiv
import Theorems.hex_5c.hex_80.Thm_N4Code_linCode_swap13_equiv
import Theorems.hex_32.hex_1d.Thm_N4Code_linCode_m1_direct_transport
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k n : ℕ} (hk : 1 ≤ k) (hn : n = k + 1 + k + k)
    (hsum : (k + 1) + (k + 1) + (k - 1) = n) :
    UniversalStrictBetter (linCode (k + 2) k (k - 1) (by omega))
      (linCode (k + 1) (k + 1) (k - 1) hsum) := by
  have hsum1 : k + (k + 2) + (k - 1) = n := by omega
  have hpar : SameParity (k + 1) (k + 1) (k - 1) := by
    have h1 : Even (k + 1) ↔ Even (k - 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this]
      exact even_add_two_iff (k - 1)
    simp [SameParity, h1]
  have hcmp := (linear_compare (k + 1) (k + 1) (k - 1) (by omega : 0 < k + 1)).2.1 hpar
  have hdom : UniversalStrictBetter (linCode k (k + 2) (k - 1) hsum1)
      (linCode (k + 1) (k + 1) (k - 1) hsum) :=
    linCode_m1_direct_transport (by omega : 1 ≤ k + 1) hsum hsum1 (hcmp.2 (by omega : 2 ≤ k + 1))
  have hsumA : (k - 1) + (k + 2) + k = n := by omega
  have hsumB : (k - 1) + k + (k + 2) = n := by omega
  have hsum2 : (k + 2) + k + (k - 1) = n := by omega
  have e0 : Equivalent (linCode k (k + 2) (k - 1) hsum1) (linCode (k - 1) (k + 2) k hsumA) :=
    linCode_swap13_equiv hsum1 hsumA
  have e1 : Equivalent (linCode (k - 1) (k + 2) k hsumA) (linCode (k - 1) k (k + 2) hsumB) :=
    linCode_swap23_equiv hsumA hsumB
  have e2 : Equivalent (linCode (k - 1) k (k + 2) hsumB) (linCode (k + 2) k (k - 1) hsum2) :=
    linCode_swap13_equiv hsumB hsum2
  have hEq : Equivalent (linCode k (k + 2) (k - 1) hsum1) (linCode (k + 2) k (k - 1) hsum2) :=
    equivalent_trans (equivalent_trans e0 e1) e2
  exact universalStrictBetter_of_equiv_left hEq hdom
end N4Code
