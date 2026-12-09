-- Prove2me | solution 1 for DistanceLaplacianCore.wheel_coprime_4m_plus_1_and_m
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:58:40.480334+00:00
-- url     : https://prove2.me/submissions/2db9a99e-8ebf-4059-b165-bfd445b96d37

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (m : Nat) :
    Nat.gcd (4 * m + 1) m = 1 := by
  by_cases h0 : m = 0
  · subst h0; decide
  · by_cases h1 : m = 1
    · subst h1; decide
    · rw [Nat.gcd_comm, Nat.gcd_rec]
      have hmod : (4 * m + 1) % m = 1 := by
        have : 4 * m + 1 = 1 + m * 4 := by omega
        rw [this, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact Nat.gcd_one_left m
