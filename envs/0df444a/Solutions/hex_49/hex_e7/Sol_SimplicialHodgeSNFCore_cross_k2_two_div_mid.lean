-- Prove2me | solution 1 for SimplicialHodgeSNFCore.cross_k2_two_div_mid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:13:11.825327+00:00
-- url     : https://prove2.me/submissions/e9ca52d6-161e-4fbf-8004-3c697b0e53ab

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (s : Nat) :
    2 ∣ (2 * s + 2) * (2 * s + 4) := by
  exact ⟨(s + 1) * (2 * s + 4), by
    have h1 : 2 * s + 2 = 2 * (s + 1) := by omega
    rw [h1, Nat.mul_assoc]⟩
