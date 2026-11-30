-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Spectral.logSum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:52:42.351286+00:00
-- url     : https://prove2.me/submissions/49209495-d8cd-42cc-b61e-13030c227b81

import Theorems.hex_01.hex_bc.Thm_CKKSPrecision_FourierUnits_Spectral_logSum_double
import Theorems.hex_76.hex_73.Thm_CKKSPrecision_FourierUnits_Spectral_logSum_ne_zero_of_odd

set_option autoImplicit false

open CKKSPrecision.FourierUnits.Spectral in
theorem solution (q k : ℕ) (hk0 : 0 < k) (hk : k < 2 ^ (q + 1)) : logSum q k ≠ 0 := by
  induction q generalizing k with
  | zero =>
    have : k = 1 := by simp at hk; omega
    subst this
    exact logSum_ne_zero_of_odd 0 1 odd_one
  | succ q ih =>
    rcases Nat.even_or_odd k with ⟨k', hk'⟩ | hodd
    · have hk2 : k = 2 * k' := by omega
      subst hk2
      rw [logSum_double]
      apply ih k' (by omega)
      have : 2 ^ (q + 1 + 1) = 2 * 2 ^ (q + 1) := by ring
      omega
    · exact logSum_ne_zero_of_odd _ _ hodd
