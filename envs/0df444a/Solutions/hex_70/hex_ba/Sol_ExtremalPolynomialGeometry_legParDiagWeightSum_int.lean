-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legParDiagWeightSum_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:39:11.734219+00:00
-- url     : https://prove2.me/submissions/3ac87269-391b-49c0-b4cd-4ca16ca29bee

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_3e.hex_4a.Thm_ExtremalPolynomialGeometry_legParDiagWeightSum_closed

open ExtremalPolynomialGeometry

theorem solution (n : Nat) :
    6 * (legParDiagWeightSum (n + 1) : Int)
      = ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3) * ((n : Int) + 4)
        * (((n : Int) + 1) ^ 2 + 3 * ((n : Int) + 1) - 1) := by
  have hdw := legParDiagWeightSum_closed (n + 1)
  have hge : 1 ≤ (n + 1) ^ 2 + 3 * (n + 1) := by
    have : 0 ≤ (n + 1) ^ 2 := Nat.zero_le _
    omega
  have hcast : (((n + 1) ^ 2 + 3 * (n + 1) - 1 : Nat) : Int)
                 = ((n : Int) + 1) ^ 2 + 3 * ((n : Int) + 1) - 1 := by
    rw [Int.ofNat_sub hge]
    push_cast
    rfl
  have h1 : (6 * legParDiagWeightSum (n + 1) : Int)
              = ((n + 1) * (n + 2) * (n + 3) * (n + 4) * ((n + 1) ^ 2 + 3 * (n + 1) - 1) : Nat) := by
    exact_mod_cast hdw
  push_cast at h1
  rw [hcast] at h1
  grind
