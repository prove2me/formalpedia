-- Prove2me | solution 2 for ParityEntropyCodeV3.walsh_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:39:29.788891+00:00
-- url     : https://prove2.me/submissions/9c2c8662-742d-4ac0-af09-e30c772f1a7a

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_92.hex_5d.Thm_ParityEntropyCodeV3_sumRange_congr
import Theorems.hex_64.hex_c0.Thm_ParityEntropyCodeV3_walsh_mul_eq_xor
import Theorems.hex_1a.hex_7d.Thm_ParityEntropyCodeV3_walsh_sum_zero_or_pow2
import Theorems.hex_e1.hex_55.Thm_ParityEntropyCodeV3_xor_eq_zero_iff
import Theorems.hex_32.hex_77.Thm_ParityEntropyCodeV3_xor_lt_pow2

open ParityEntropyCodeV3

theorem solution (n S T : Nat) (hS : S < 2 ^ n) (hT : T < 2 ^ n) :
    sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      if S == T then ((2 ^ n : Nat) : Int) else 0 := by
  have h1 : sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      sumRange (2 ^ n) (fun x => walsh n (S ^^^ T) x) := by
    apply sumRange_congr
    intro x _
    exact walsh_mul_eq_xor n S T x
  rw [h1, walsh_sum_zero_or_pow2 n (S ^^^ T) (xor_lt_pow2 n S T hS hT)]
  by_cases hST : S = T
  · subst hST
    simp [Nat.xor_self]
  · have hne : S ^^^ T ≠ 0 := by
      intro hc; exact hST ((xor_eq_zero_iff S T).mp hc)
    simp [hST, hne]
