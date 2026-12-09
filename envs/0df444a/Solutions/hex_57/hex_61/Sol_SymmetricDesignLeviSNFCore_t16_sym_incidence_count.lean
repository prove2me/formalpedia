-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t16_sym_incidence_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:50:05.920478+00:00
-- url     : https://prove2.me/submissions/8952dfea-4e20-4113-9b27-75fed839ae09

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution (v k lam : Nat) (h : lam * (v - 1) + k = k * k) :
    k * (k - 1) = lam * (v - 1) ∨ k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · right; rfl
  · left
    have h1 : k * (k - 1) + k = k * k := by
      have hk1 : k - 1 + 1 = k := by omega
      calc k * (k - 1) + k = k * (k - 1) + k * 1 := by rw [Nat.mul_one]
        _ = k * ((k - 1) + 1) := (Nat.mul_add k (k - 1) 1).symm
        _ = k * k := by rw [hk1]
    omega
