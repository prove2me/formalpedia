-- Prove2me | solution 1 for Erdos274.Step4Criterion.step4Crit_of_range3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:15.815832+00:00
-- url     : https://prove2.me/submissions/6bb9c155-7541-4021-a367-b404af881470

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_cf.hex_55.Thm_Erdos274_Step4Criterion_step4Crit_of_bounds
public import Theorems.hex_7c.hex_ac.Thm_Erdos274_PrimeOrder_piBelow_mono
public import Theorems.hex_89.hex_9b.Thm_Erdos274_PrimeOrder_piBelow_nonneg
public import Theorems.hex_fb.hex_48.Thm_Erdos274_PrimeOrder_rangeBound3_nonneg
public import Theorems.hex_52.hex_8b.Thm_Erdos274_PrimeOrder_sOrd_le_rangeBound3


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {a b p : ℕ} (hp : p.Prime) (ha : 5 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (h : piBelow b * (rangeBound3 a b + 1 / ((a : ℚ) - 1)) < 1) : step4Crit p := by
  refine step4Crit_of_bounds (by omega) (piBelow_mono hpb)
    (sOrd_le_rangeBound3 hp (ha.trans hap) hap hpb) (lt_of_le_of_lt ?_ h)
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (5 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  have hap' : (a : ℚ) - 1 ≤ (p : ℚ) - 1 := by
    have : (a : ℚ) ≤ p := by exact_mod_cast hap
    linarith
  have hinv : 1 / ((p : ℚ) - 1) ≤ 1 / ((a : ℚ) - 1) := one_div_le_one_div_of_le ha1 hap'
  have := rangeBound3_nonneg a b
  have := piBelow_nonneg b
  gcongr
end Erdos274.Step4Criterion
