-- Prove2me | solution 1 for N4Code.r1_ideals_equal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:19.93794+00:00
-- url     : https://prove2.me/submissions/167ed2cb-05c1-480b-93a2-0285679ee7af

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f7.hex_25.Thm_N4Code_universalEqual_of_equiv_left
import Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
import Theorems.hex_19.hex_a2.Thm_N4Code_universalEqual_trans
import Theorems.hex_c1.hex_24.Thm_N4Code_even_add_two_iff
import Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
import Theorems.hex_5c.hex_80.Thm_N4Code_linCode_swap13_equiv
import Theorems.hex_b9.hex_ea.Thm_N4Code_linCode_m1_equal_transport
import Theorems.hex_92.hex_83.Thm_N4Code_universalEqual_refl
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k n : ℕ} (hk : 1 ≤ k) (hn : n = k + 1 + k + k)
    (hsumI1 : (k + 1) + k + k = n) (hsumI2 : (k + 2) + k + (k - 1) = n) :
    UniversalEqual (linCode (k + 1) k k hsumI1) (linCode (k + 2) k (k - 1) hsumI2) := by
  have hsumA : k + k + (k + 1) = n := by omega
  have hsumD : (k - 1) + k + (k + 2) = n := by omega
  have hpar : SameParity k (k + 2) k := by
    have h1 : Even (k + 2) ↔ Even k := by
      exact even_add_two_iff k
    simp [SameParity, h1]
  have hcmp := (linear_compare k (k + 1) k (by omega : 0 < k)).1 hpar
  have hT : UniversalEqual (linCode (k - 1) k (k + 2) (by omega : (k - 1) + k + (k + 2) = n))
      (linCode k k (k + 1) hsumA) := by
    have hT0 := linCode_m1_equal_transport (a := k) (b := k) (c := k + 1)
      (by omega : 1 ≤ k) hsumA (by omega : (k - 1) + k + (k + 2) = n) hcmp
    exact hT0
  have eL0 : Equivalent (linCode k k (k + 1) hsumA) (linCode (k + 1) k k hsumI1) :=
    linCode_swap13_equiv hsumA hsumI1
  have hL : UniversalEqual (linCode (k + 1) k k hsumI1) (linCode k k (k + 1) hsumA) :=
    universalEqual_of_equiv_left eL0 (universalEqual_refl (linCode k k (k + 1) hsumA))
  have hR : UniversalEqual (linCode (k - 1) k (k + 2) hsumD) (linCode (k + 2) k (k - 1) hsumI2) :=
    universalEqual_of_equiv_left (equivalent_symm (linCode_swap13_equiv hsumD hsumI2))
      (universalEqual_refl (linCode (k + 2) k (k - 1) hsumI2))
  exact universalEqual_trans (universalEqual_trans hL (universalEqual_symm hT)) hR
end N4Code
