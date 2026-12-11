-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_dual_lp_expectation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:34:32.880901+00:00
-- url     : https://prove2.me/submissions/77e867e1-aeb4-48b4-b2b0-404fc3d4545b

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_f5.hex_55.Thm_Airr_8DCR4W_DerandSunflowerSharp_even_krawtchouk_dual_lp_expectation
import Theorems.hex_6f.hex_21.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_congr
import Theorems.hex_b7.hex_5c.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_zero

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b m k : Nat) :
    muSum (a : Int) (b : Int) (m + 1) (oddKrawCert (a : Int) (b : Int) k) =
      (b : Int) * (((a + b : Nat) : Int) ^ m * (b : Int) ^ k * (biasedSum a b m k : Int)) := by
  unfold muSum
  have hf : ∀ xs, oddKrawCert (a : Int) (b : Int) k (false :: xs) =
      krawPoly (a : Int) (b : Int) k xs * krawPoly (a : Int) (b : Int) k xs := by
    intro xs; unfold oddKrawCert; simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
  have ht : ∀ xs, oddKrawCert (a : Int) (b : Int) k (true :: xs) = 0 := by
    intro xs; unfold oddKrawCert; simp only [↓reduceIte, Int.zero_mul]
  rw [muSum_congr _ _ m _ _ hf, muSum_congr _ _ m _ _ ht,
      even_krawtchouk_dual_lp_expectation a b m k, muSum_zero, Int.mul_zero, Int.add_zero]
