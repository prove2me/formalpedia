-- Prove2me | solution 1 for PermutohedronHallSharp.tail_split_ineq_all_s_ge_7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:30:16.923769+00:00
-- url     : https://prove2.me/submissions/c588f56b-7230-4597-b717-84742fde7778

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF
import Theorems.hex_78.hex_c9.Thm_PermutohedronHallSharp_omegaA_tail

open PermutohedronHallSharp

theorem solution (s : Nat) (hs : s ≥ 7) :
    (300 : Int) ≤ Int.ofNat s * twoRhsA 2 (s - 2) := by
  by_cases h7 : s = 7
  · rw [h7]; decide
  · have hs8 : s ≥ 8 := by omega
    have hm6 : s - 2 ≥ 6 := by omega
    have hval : twoRhsA 2 (s - 2) = 82 := by
      unfold twoRhsA
      rw [omegaA_tail (s - 2) hm6]
      have h2 : omegaA 2 = 116 := rfl
      rw [h2]
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [hval]
    simp only [Int.ofNat_eq_natCast]
    omega
