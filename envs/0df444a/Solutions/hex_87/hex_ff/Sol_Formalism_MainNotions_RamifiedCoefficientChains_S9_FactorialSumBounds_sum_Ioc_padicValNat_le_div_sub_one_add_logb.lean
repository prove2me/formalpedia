-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_Ioc_padicValNat_le_div_sub_one_add_logb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:11:32.006579+00:00
-- url     : https://prove2.me/submissions/1f2c7cc3-26e4-4ade-a108-5c60590223e7

import Mathlib
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumSubEqSumIocOfSub
import Theorems.hex_56.hex_e0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_sum_Ioc_zero_eq_factorial
import Theorems.hex_b8.hex_73.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_padicValNat_factorial_le_div_sub_one
import Theorems.hex_90.hex_e6.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_padicValNat_choose_le_logb__a03ff5e0d3bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Finset
variable (l : ℕ) [hl : Fact l.Prime]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
theorem _root_.solution (k0 k1 : ℕ) (h : k0 ≤ k1) :
    ((∑ m ∈ Ioc k0 k1, padicValNat l m : ℕ) : ℝ) ≤
      ((k1 - k0 : ℕ) : ℝ) / ((l : ℝ) - 1) + Real.logb l k1 := by
  have hsplit : ∑ m ∈ Ioc 0 k0, padicValNat l m + ∑ m ∈ Ioc k0 k1, padicValNat l m
      = ∑ m ∈ Ioc 0 k1, padicValNat l m :=
    Finset.sum_Ioc_consecutive _ (Nat.zero_le k0) h
  rw [sum_Ioc_zero_eq_factorial, sum_Ioc_zero_eq_factorial] at hsplit
  have hA : k1.choose k0 * k0.factorial ≠ 0 :=
    mul_ne_zero (Nat.choose_pos h).ne' (Nat.factorial_ne_zero k0)
  have hfac : k1.factorial = k1.choose k0 * k0.factorial * (k1 - k0).factorial :=
    (Nat.choose_mul_factorial_mul_factorial h).symm
  rw [hfac, padicValNat.mul hA (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.choose_pos h).ne' (Nat.factorial_ne_zero k0)] at hsplit
  have heq : ∑ m ∈ Ioc k0 k1, padicValNat l m
      = padicValNat l (k1.choose k0) + padicValNat l (k1 - k0).factorial := by omega
  rw [heq, Nat.cast_add]
  have h2 := padicValNat_factorial_le_div_sub_one l (k1 - k0)
  have h3 := padicValNat_choose_le_logb' l k1 k0
  linarith
end Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
