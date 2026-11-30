-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.power21_contains_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-06T19:53:53.491191+00:00
-- url     : https://prove2.me/submissions/c8cc68c8-2cee-48bc-9fbf-e0e661de55e7

import Mathlib
import Definitions.hex_c1.hex_d5.Def_OAIQ098E126
import Theorems.hex_67.hex_c5.Thm_OAI_SharpPlanar_CachedData_power16_contains_e
import Theorems.hex_91.hex_27.Thm_OAI_SharpPlanar_IntegerBasis_exp_direct_step_e
import Theorems.hex_aa.hex_80.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Powers20
attribute [-instance] _root_.OAI.SharpPlanar.IntegerIntervals.instDecidableSqNormCheck
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma power17_r0_0_eq : ∀ k : Fin 16, power17Expr 0 0 k = power17_r0_0 k := by decide +kernel
lemma power17_r0_1_eq : ∀ k : Fin 16, power17Expr 0 1 k = power17_r0_1 k := by decide +kernel
lemma power17_r0_2_eq : ∀ k : Fin 16, power17Expr 0 2 k = power17_r0_2 k := by decide +kernel
lemma power17_r0_3_eq : ∀ k : Fin 16, power17Expr 0 3 k = power17_r0_3 k := by decide +kernel
lemma power17_r0_4_eq : ∀ k : Fin 16, power17Expr 0 4 k = power17_r0_4 k := by decide +kernel
lemma power17_r0_5_eq : ∀ k : Fin 16, power17Expr 0 5 k = power17_r0_5 k := by decide +kernel
lemma power17_r0_6_eq : ∀ k : Fin 16, power17Expr 0 6 k = power17_r0_6 k := by decide +kernel
lemma power17_r0_7_eq : ∀ k : Fin 16, power17Expr 0 7 k = power17_r0_7 k := by decide +kernel
lemma power17_r0_8_eq : ∀ k : Fin 16, power17Expr 0 8 k = power17_r0_8 k := by decide +kernel
lemma power17_r0_9_eq : ∀ k : Fin 16, power17Expr 0 9 k = power17_r0_9 k := by decide +kernel
lemma power17_r0_10_eq : ∀ k : Fin 16, power17Expr 0 10 k = power17_r0_10 k := by decide +kernel
lemma power17_r0_11_eq : ∀ k : Fin 16, power17Expr 0 11 k = power17_r0_11 k := by decide +kernel
lemma power17_r0_12_eq : ∀ k : Fin 16, power17Expr 0 12 k = power17_r0_12 k := by decide +kernel
lemma power17_r0_13_eq : ∀ k : Fin 16, power17Expr 0 13 k = power17_r0_13 k := by decide +kernel
lemma power17_r0_14_eq : ∀ k : Fin 16, power17Expr 0 14 k = power17_r0_14 k := by decide +kernel
lemma power17_r0_15_eq : ∀ k : Fin 16, power17Expr 0 15 k = power17_r0_15 k := by decide +kernel
lemma power17_r0_eq (i k : Fin 16) : power17Expr 0 i k = power17_r0 i k := by
  fin_cases i
  · exact power17_r0_0_eq k
  · exact power17_r0_1_eq k
  · exact power17_r0_2_eq k
  · exact power17_r0_3_eq k
  · exact power17_r0_4_eq k
  · exact power17_r0_5_eq k
  · exact power17_r0_6_eq k
  · exact power17_r0_7_eq k
  · exact power17_r0_8_eq k
  · exact power17_r0_9_eq k
  · exact power17_r0_10_eq k
  · exact power17_r0_11_eq k
  · exact power17_r0_12_eq k
  · exact power17_r0_13_eq k
  · exact power17_r0_14_eq k
  · exact power17_r0_15_eq k
lemma power17_r1_0_eq : ∀ k : Fin 16, power17Expr 1 0 k = power17_r1_0 k := by decide +kernel
lemma power17_r1_1_eq : ∀ k : Fin 16, power17Expr 1 1 k = power17_r1_1 k := by decide +kernel
lemma power17_r1_2_eq : ∀ k : Fin 16, power17Expr 1 2 k = power17_r1_2 k := by decide +kernel
lemma power17_r1_3_eq : ∀ k : Fin 16, power17Expr 1 3 k = power17_r1_3 k := by decide +kernel
lemma power17_r1_4_eq : ∀ k : Fin 16, power17Expr 1 4 k = power17_r1_4 k := by decide +kernel
lemma power17_r1_5_eq : ∀ k : Fin 16, power17Expr 1 5 k = power17_r1_5 k := by decide +kernel
lemma power17_r1_6_eq : ∀ k : Fin 16, power17Expr 1 6 k = power17_r1_6 k := by decide +kernel
lemma power17_r1_7_eq : ∀ k : Fin 16, power17Expr 1 7 k = power17_r1_7 k := by decide +kernel
lemma power17_r1_8_eq : ∀ k : Fin 16, power17Expr 1 8 k = power17_r1_8 k := by decide +kernel
lemma power17_r1_9_eq : ∀ k : Fin 16, power17Expr 1 9 k = power17_r1_9 k := by decide +kernel
lemma power17_r1_10_eq : ∀ k : Fin 16, power17Expr 1 10 k = power17_r1_10 k := by decide +kernel
lemma power17_r1_11_eq : ∀ k : Fin 16, power17Expr 1 11 k = power17_r1_11 k := by decide +kernel
lemma power17_r1_12_eq : ∀ k : Fin 16, power17Expr 1 12 k = power17_r1_12 k := by decide +kernel
lemma power17_r1_13_eq : ∀ k : Fin 16, power17Expr 1 13 k = power17_r1_13 k := by decide +kernel
lemma power17_r1_14_eq : ∀ k : Fin 16, power17Expr 1 14 k = power17_r1_14 k := by decide +kernel
lemma power17_r1_15_eq : ∀ k : Fin 16, power17Expr 1 15 k = power17_r1_15 k := by decide +kernel
lemma power17_r1_eq (i k : Fin 16) : power17Expr 1 i k = power17_r1 i k := by
  fin_cases i
  · exact power17_r1_0_eq k
  · exact power17_r1_1_eq k
  · exact power17_r1_2_eq k
  · exact power17_r1_3_eq k
  · exact power17_r1_4_eq k
  · exact power17_r1_5_eq k
  · exact power17_r1_6_eq k
  · exact power17_r1_7_eq k
  · exact power17_r1_8_eq k
  · exact power17_r1_9_eq k
  · exact power17_r1_10_eq k
  · exact power17_r1_11_eq k
  · exact power17_r1_12_eq k
  · exact power17_r1_13_eq k
  · exact power17_r1_14_eq k
  · exact power17_r1_15_eq k
lemma power17_r2_0_eq : ∀ k : Fin 16, power17Expr 2 0 k = power17_r2_0 k := by decide +kernel
lemma power17_r2_1_eq : ∀ k : Fin 16, power17Expr 2 1 k = power17_r2_1 k := by decide +kernel
lemma power17_r2_2_eq : ∀ k : Fin 16, power17Expr 2 2 k = power17_r2_2 k := by decide +kernel
lemma power17_r2_3_eq : ∀ k : Fin 16, power17Expr 2 3 k = power17_r2_3 k := by decide +kernel
lemma power17_r2_4_eq : ∀ k : Fin 16, power17Expr 2 4 k = power17_r2_4 k := by decide +kernel
lemma power17_r2_5_eq : ∀ k : Fin 16, power17Expr 2 5 k = power17_r2_5 k := by decide +kernel
lemma power17_r2_6_eq : ∀ k : Fin 16, power17Expr 2 6 k = power17_r2_6 k := by decide +kernel
lemma power17_r2_7_eq : ∀ k : Fin 16, power17Expr 2 7 k = power17_r2_7 k := by decide +kernel
lemma power17_r2_8_eq : ∀ k : Fin 16, power17Expr 2 8 k = power17_r2_8 k := by decide +kernel
lemma power17_r2_9_eq : ∀ k : Fin 16, power17Expr 2 9 k = power17_r2_9 k := by decide +kernel
lemma power17_r2_10_eq : ∀ k : Fin 16, power17Expr 2 10 k = power17_r2_10 k := by decide +kernel
lemma power17_r2_11_eq : ∀ k : Fin 16, power17Expr 2 11 k = power17_r2_11 k := by decide +kernel
lemma power17_r2_12_eq : ∀ k : Fin 16, power17Expr 2 12 k = power17_r2_12 k := by decide +kernel
lemma power17_r2_13_eq : ∀ k : Fin 16, power17Expr 2 13 k = power17_r2_13 k := by decide +kernel
lemma power17_r2_14_eq : ∀ k : Fin 16, power17Expr 2 14 k = power17_r2_14 k := by decide +kernel
lemma power17_r2_15_eq : ∀ k : Fin 16, power17Expr 2 15 k = power17_r2_15 k := by decide +kernel
lemma power17_r2_eq (i k : Fin 16) : power17Expr 2 i k = power17_r2 i k := by
  fin_cases i
  · exact power17_r2_0_eq k
  · exact power17_r2_1_eq k
  · exact power17_r2_2_eq k
  · exact power17_r2_3_eq k
  · exact power17_r2_4_eq k
  · exact power17_r2_5_eq k
  · exact power17_r2_6_eq k
  · exact power17_r2_7_eq k
  · exact power17_r2_8_eq k
  · exact power17_r2_9_eq k
  · exact power17_r2_10_eq k
  · exact power17_r2_11_eq k
  · exact power17_r2_12_eq k
  · exact power17_r2_13_eq k
  · exact power17_r2_14_eq k
  · exact power17_r2_15_eq k
lemma power17_r3_0_eq : ∀ k : Fin 16, power17Expr 3 0 k = power17_r3_0 k := by decide +kernel
lemma power17_r3_1_eq : ∀ k : Fin 16, power17Expr 3 1 k = power17_r3_1 k := by decide +kernel
lemma power17_r3_2_eq : ∀ k : Fin 16, power17Expr 3 2 k = power17_r3_2 k := by decide +kernel
lemma power17_r3_3_eq : ∀ k : Fin 16, power17Expr 3 3 k = power17_r3_3 k := by decide +kernel
lemma power17_r3_4_eq : ∀ k : Fin 16, power17Expr 3 4 k = power17_r3_4 k := by decide +kernel
lemma power17_r3_5_eq : ∀ k : Fin 16, power17Expr 3 5 k = power17_r3_5 k := by decide +kernel
lemma power17_r3_6_eq : ∀ k : Fin 16, power17Expr 3 6 k = power17_r3_6 k := by decide +kernel
lemma power17_r3_7_eq : ∀ k : Fin 16, power17Expr 3 7 k = power17_r3_7 k := by decide +kernel
lemma power17_r3_8_eq : ∀ k : Fin 16, power17Expr 3 8 k = power17_r3_8 k := by decide +kernel
lemma power17_r3_9_eq : ∀ k : Fin 16, power17Expr 3 9 k = power17_r3_9 k := by decide +kernel
lemma power17_r3_10_eq : ∀ k : Fin 16, power17Expr 3 10 k = power17_r3_10 k := by decide +kernel
lemma power17_r3_11_eq : ∀ k : Fin 16, power17Expr 3 11 k = power17_r3_11 k := by decide +kernel
lemma power17_r3_12_eq : ∀ k : Fin 16, power17Expr 3 12 k = power17_r3_12 k := by decide +kernel
lemma power17_r3_13_eq : ∀ k : Fin 16, power17Expr 3 13 k = power17_r3_13 k := by decide +kernel
lemma power17_r3_14_eq : ∀ k : Fin 16, power17Expr 3 14 k = power17_r3_14 k := by decide +kernel
lemma power17_r3_15_eq : ∀ k : Fin 16, power17Expr 3 15 k = power17_r3_15 k := by decide +kernel
lemma power17_r3_eq (i k : Fin 16) : power17Expr 3 i k = power17_r3 i k := by
  fin_cases i
  · exact power17_r3_0_eq k
  · exact power17_r3_1_eq k
  · exact power17_r3_2_eq k
  · exact power17_r3_3_eq k
  · exact power17_r3_4_eq k
  · exact power17_r3_5_eq k
  · exact power17_r3_6_eq k
  · exact power17_r3_7_eq k
  · exact power17_r3_8_eq k
  · exact power17_r3_9_eq k
  · exact power17_r3_10_eq k
  · exact power17_r3_11_eq k
  · exact power17_r3_12_eq k
  · exact power17_r3_13_eq k
  · exact power17_r3_14_eq k
  · exact power17_r3_15_eq k
lemma power17_r4_0_eq : ∀ k : Fin 16, power17Expr 4 0 k = power17_r4_0 k := by decide +kernel
lemma power17_r4_1_eq : ∀ k : Fin 16, power17Expr 4 1 k = power17_r4_1 k := by decide +kernel
lemma power17_r4_2_eq : ∀ k : Fin 16, power17Expr 4 2 k = power17_r4_2 k := by decide +kernel
lemma power17_r4_3_eq : ∀ k : Fin 16, power17Expr 4 3 k = power17_r4_3 k := by decide +kernel
lemma power17_r4_4_eq : ∀ k : Fin 16, power17Expr 4 4 k = power17_r4_4 k := by decide +kernel
lemma power17_r4_5_eq : ∀ k : Fin 16, power17Expr 4 5 k = power17_r4_5 k := by decide +kernel
lemma power17_r4_6_eq : ∀ k : Fin 16, power17Expr 4 6 k = power17_r4_6 k := by decide +kernel
lemma power17_r4_7_eq : ∀ k : Fin 16, power17Expr 4 7 k = power17_r4_7 k := by decide +kernel
lemma power17_r4_8_eq : ∀ k : Fin 16, power17Expr 4 8 k = power17_r4_8 k := by decide +kernel
lemma power17_r4_9_eq : ∀ k : Fin 16, power17Expr 4 9 k = power17_r4_9 k := by decide +kernel
lemma power17_r4_10_eq : ∀ k : Fin 16, power17Expr 4 10 k = power17_r4_10 k := by decide +kernel
lemma power17_r4_11_eq : ∀ k : Fin 16, power17Expr 4 11 k = power17_r4_11 k := by decide +kernel
lemma power17_r4_12_eq : ∀ k : Fin 16, power17Expr 4 12 k = power17_r4_12 k := by decide +kernel
lemma power17_r4_13_eq : ∀ k : Fin 16, power17Expr 4 13 k = power17_r4_13 k := by decide +kernel
lemma power17_r4_14_eq : ∀ k : Fin 16, power17Expr 4 14 k = power17_r4_14 k := by decide +kernel
lemma power17_r4_15_eq : ∀ k : Fin 16, power17Expr 4 15 k = power17_r4_15 k := by decide +kernel
lemma power17_r4_eq (i k : Fin 16) : power17Expr 4 i k = power17_r4 i k := by
  fin_cases i
  · exact power17_r4_0_eq k
  · exact power17_r4_1_eq k
  · exact power17_r4_2_eq k
  · exact power17_r4_3_eq k
  · exact power17_r4_4_eq k
  · exact power17_r4_5_eq k
  · exact power17_r4_6_eq k
  · exact power17_r4_7_eq k
  · exact power17_r4_8_eq k
  · exact power17_r4_9_eq k
  · exact power17_r4_10_eq k
  · exact power17_r4_11_eq k
  · exact power17_r4_12_eq k
  · exact power17_r4_13_eq k
  · exact power17_r4_14_eq k
  · exact power17_r4_15_eq k
lemma power17_r5_0_eq : ∀ k : Fin 16, power17Expr 5 0 k = power17_r5_0 k := by decide +kernel
lemma power17_r5_1_eq : ∀ k : Fin 16, power17Expr 5 1 k = power17_r5_1 k := by decide +kernel
lemma power17_r5_2_eq : ∀ k : Fin 16, power17Expr 5 2 k = power17_r5_2 k := by decide +kernel
lemma power17_r5_3_eq : ∀ k : Fin 16, power17Expr 5 3 k = power17_r5_3 k := by decide +kernel
lemma power17_r5_4_eq : ∀ k : Fin 16, power17Expr 5 4 k = power17_r5_4 k := by decide +kernel
lemma power17_r5_5_eq : ∀ k : Fin 16, power17Expr 5 5 k = power17_r5_5 k := by decide +kernel
lemma power17_r5_6_eq : ∀ k : Fin 16, power17Expr 5 6 k = power17_r5_6 k := by decide +kernel
lemma power17_r5_7_eq : ∀ k : Fin 16, power17Expr 5 7 k = power17_r5_7 k := by decide +kernel
lemma power17_r5_8_eq : ∀ k : Fin 16, power17Expr 5 8 k = power17_r5_8 k := by decide +kernel
lemma power17_r5_9_eq : ∀ k : Fin 16, power17Expr 5 9 k = power17_r5_9 k := by decide +kernel
lemma power17_r5_10_eq : ∀ k : Fin 16, power17Expr 5 10 k = power17_r5_10 k := by decide +kernel
lemma power17_r5_11_eq : ∀ k : Fin 16, power17Expr 5 11 k = power17_r5_11 k := by decide +kernel
lemma power17_r5_12_eq : ∀ k : Fin 16, power17Expr 5 12 k = power17_r5_12 k := by decide +kernel
lemma power17_r5_13_eq : ∀ k : Fin 16, power17Expr 5 13 k = power17_r5_13 k := by decide +kernel
lemma power17_r5_14_eq : ∀ k : Fin 16, power17Expr 5 14 k = power17_r5_14 k := by decide +kernel
lemma power17_r5_15_eq : ∀ k : Fin 16, power17Expr 5 15 k = power17_r5_15 k := by decide +kernel
lemma power17_r5_eq (i k : Fin 16) : power17Expr 5 i k = power17_r5 i k := by
  fin_cases i
  · exact power17_r5_0_eq k
  · exact power17_r5_1_eq k
  · exact power17_r5_2_eq k
  · exact power17_r5_3_eq k
  · exact power17_r5_4_eq k
  · exact power17_r5_5_eq k
  · exact power17_r5_6_eq k
  · exact power17_r5_7_eq k
  · exact power17_r5_8_eq k
  · exact power17_r5_9_eq k
  · exact power17_r5_10_eq k
  · exact power17_r5_11_eq k
  · exact power17_r5_12_eq k
  · exact power17_r5_13_eq k
  · exact power17_r5_14_eq k
  · exact power17_r5_15_eq k
lemma power17_eq (j : Fin 6) (i k : Fin 16) : power17Expr j i k = power17 j i k := by
  fin_cases j
  · exact power17_r0_eq i k
  · exact power17_r1_eq i k
  · exact power17_r2_eq i k
  · exact power17_r3_eq i k
  · exact power17_r4_eq i k
  · exact power17_r5_eq i k
lemma power17_contains (j : Fin 6) (i k : Fin 16) :
    (power17 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(17:ℕ))) := by
  rw [← power17_eq]
  unfold power17Expr
  convert exp_direct_step_e (power16_contains_e j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power18_r0_0_eq : ∀ k : Fin 16, power18Expr 0 0 k = power18_r0_0 k := by decide +kernel
lemma power18_r0_1_eq : ∀ k : Fin 16, power18Expr 0 1 k = power18_r0_1 k := by decide +kernel
lemma power18_r0_2_eq : ∀ k : Fin 16, power18Expr 0 2 k = power18_r0_2 k := by decide +kernel
lemma power18_r0_3_eq : ∀ k : Fin 16, power18Expr 0 3 k = power18_r0_3 k := by decide +kernel
lemma power18_r0_4_eq : ∀ k : Fin 16, power18Expr 0 4 k = power18_r0_4 k := by decide +kernel
lemma power18_r0_5_eq : ∀ k : Fin 16, power18Expr 0 5 k = power18_r0_5 k := by decide +kernel
lemma power18_r0_6_eq : ∀ k : Fin 16, power18Expr 0 6 k = power18_r0_6 k := by decide +kernel
lemma power18_r0_7_eq : ∀ k : Fin 16, power18Expr 0 7 k = power18_r0_7 k := by decide +kernel
lemma power18_r0_8_eq : ∀ k : Fin 16, power18Expr 0 8 k = power18_r0_8 k := by decide +kernel
lemma power18_r0_9_eq : ∀ k : Fin 16, power18Expr 0 9 k = power18_r0_9 k := by decide +kernel
lemma power18_r0_10_eq : ∀ k : Fin 16, power18Expr 0 10 k = power18_r0_10 k := by decide +kernel
lemma power18_r0_11_eq : ∀ k : Fin 16, power18Expr 0 11 k = power18_r0_11 k := by decide +kernel
lemma power18_r0_12_eq : ∀ k : Fin 16, power18Expr 0 12 k = power18_r0_12 k := by decide +kernel
lemma power18_r0_13_eq : ∀ k : Fin 16, power18Expr 0 13 k = power18_r0_13 k := by decide +kernel
lemma power18_r0_14_eq : ∀ k : Fin 16, power18Expr 0 14 k = power18_r0_14 k := by decide +kernel
lemma power18_r0_15_eq : ∀ k : Fin 16, power18Expr 0 15 k = power18_r0_15 k := by decide +kernel
lemma power18_r0_eq (i k : Fin 16) : power18Expr 0 i k = power18_r0 i k := by
  fin_cases i
  · exact power18_r0_0_eq k
  · exact power18_r0_1_eq k
  · exact power18_r0_2_eq k
  · exact power18_r0_3_eq k
  · exact power18_r0_4_eq k
  · exact power18_r0_5_eq k
  · exact power18_r0_6_eq k
  · exact power18_r0_7_eq k
  · exact power18_r0_8_eq k
  · exact power18_r0_9_eq k
  · exact power18_r0_10_eq k
  · exact power18_r0_11_eq k
  · exact power18_r0_12_eq k
  · exact power18_r0_13_eq k
  · exact power18_r0_14_eq k
  · exact power18_r0_15_eq k
lemma power18_r1_0_eq : ∀ k : Fin 16, power18Expr 1 0 k = power18_r1_0 k := by decide +kernel
lemma power18_r1_1_eq : ∀ k : Fin 16, power18Expr 1 1 k = power18_r1_1 k := by decide +kernel
lemma power18_r1_2_eq : ∀ k : Fin 16, power18Expr 1 2 k = power18_r1_2 k := by decide +kernel
lemma power18_r1_3_eq : ∀ k : Fin 16, power18Expr 1 3 k = power18_r1_3 k := by decide +kernel
lemma power18_r1_4_eq : ∀ k : Fin 16, power18Expr 1 4 k = power18_r1_4 k := by decide +kernel
lemma power18_r1_5_eq : ∀ k : Fin 16, power18Expr 1 5 k = power18_r1_5 k := by decide +kernel
lemma power18_r1_6_eq : ∀ k : Fin 16, power18Expr 1 6 k = power18_r1_6 k := by decide +kernel
lemma power18_r1_7_eq : ∀ k : Fin 16, power18Expr 1 7 k = power18_r1_7 k := by decide +kernel
lemma power18_r1_8_eq : ∀ k : Fin 16, power18Expr 1 8 k = power18_r1_8 k := by decide +kernel
lemma power18_r1_9_eq : ∀ k : Fin 16, power18Expr 1 9 k = power18_r1_9 k := by decide +kernel
lemma power18_r1_10_eq : ∀ k : Fin 16, power18Expr 1 10 k = power18_r1_10 k := by decide +kernel
lemma power18_r1_11_eq : ∀ k : Fin 16, power18Expr 1 11 k = power18_r1_11 k := by decide +kernel
lemma power18_r1_12_eq : ∀ k : Fin 16, power18Expr 1 12 k = power18_r1_12 k := by decide +kernel
lemma power18_r1_13_eq : ∀ k : Fin 16, power18Expr 1 13 k = power18_r1_13 k := by decide +kernel
lemma power18_r1_14_eq : ∀ k : Fin 16, power18Expr 1 14 k = power18_r1_14 k := by decide +kernel
lemma power18_r1_15_eq : ∀ k : Fin 16, power18Expr 1 15 k = power18_r1_15 k := by decide +kernel
lemma power18_r1_eq (i k : Fin 16) : power18Expr 1 i k = power18_r1 i k := by
  fin_cases i
  · exact power18_r1_0_eq k
  · exact power18_r1_1_eq k
  · exact power18_r1_2_eq k
  · exact power18_r1_3_eq k
  · exact power18_r1_4_eq k
  · exact power18_r1_5_eq k
  · exact power18_r1_6_eq k
  · exact power18_r1_7_eq k
  · exact power18_r1_8_eq k
  · exact power18_r1_9_eq k
  · exact power18_r1_10_eq k
  · exact power18_r1_11_eq k
  · exact power18_r1_12_eq k
  · exact power18_r1_13_eq k
  · exact power18_r1_14_eq k
  · exact power18_r1_15_eq k
lemma power18_r2_0_eq : ∀ k : Fin 16, power18Expr 2 0 k = power18_r2_0 k := by decide +kernel
lemma power18_r2_1_eq : ∀ k : Fin 16, power18Expr 2 1 k = power18_r2_1 k := by decide +kernel
lemma power18_r2_2_eq : ∀ k : Fin 16, power18Expr 2 2 k = power18_r2_2 k := by decide +kernel
lemma power18_r2_3_eq : ∀ k : Fin 16, power18Expr 2 3 k = power18_r2_3 k := by decide +kernel
lemma power18_r2_4_eq : ∀ k : Fin 16, power18Expr 2 4 k = power18_r2_4 k := by decide +kernel
lemma power18_r2_5_eq : ∀ k : Fin 16, power18Expr 2 5 k = power18_r2_5 k := by decide +kernel
lemma power18_r2_6_eq : ∀ k : Fin 16, power18Expr 2 6 k = power18_r2_6 k := by decide +kernel
lemma power18_r2_7_eq : ∀ k : Fin 16, power18Expr 2 7 k = power18_r2_7 k := by decide +kernel
lemma power18_r2_8_eq : ∀ k : Fin 16, power18Expr 2 8 k = power18_r2_8 k := by decide +kernel
lemma power18_r2_9_eq : ∀ k : Fin 16, power18Expr 2 9 k = power18_r2_9 k := by decide +kernel
lemma power18_r2_10_eq : ∀ k : Fin 16, power18Expr 2 10 k = power18_r2_10 k := by decide +kernel
lemma power18_r2_11_eq : ∀ k : Fin 16, power18Expr 2 11 k = power18_r2_11 k := by decide +kernel
lemma power18_r2_12_eq : ∀ k : Fin 16, power18Expr 2 12 k = power18_r2_12 k := by decide +kernel
lemma power18_r2_13_eq : ∀ k : Fin 16, power18Expr 2 13 k = power18_r2_13 k := by decide +kernel
lemma power18_r2_14_eq : ∀ k : Fin 16, power18Expr 2 14 k = power18_r2_14 k := by decide +kernel
lemma power18_r2_15_eq : ∀ k : Fin 16, power18Expr 2 15 k = power18_r2_15 k := by decide +kernel
lemma power18_r2_eq (i k : Fin 16) : power18Expr 2 i k = power18_r2 i k := by
  fin_cases i
  · exact power18_r2_0_eq k
  · exact power18_r2_1_eq k
  · exact power18_r2_2_eq k
  · exact power18_r2_3_eq k
  · exact power18_r2_4_eq k
  · exact power18_r2_5_eq k
  · exact power18_r2_6_eq k
  · exact power18_r2_7_eq k
  · exact power18_r2_8_eq k
  · exact power18_r2_9_eq k
  · exact power18_r2_10_eq k
  · exact power18_r2_11_eq k
  · exact power18_r2_12_eq k
  · exact power18_r2_13_eq k
  · exact power18_r2_14_eq k
  · exact power18_r2_15_eq k
lemma power18_r3_0_eq : ∀ k : Fin 16, power18Expr 3 0 k = power18_r3_0 k := by decide +kernel
lemma power18_r3_1_eq : ∀ k : Fin 16, power18Expr 3 1 k = power18_r3_1 k := by decide +kernel
lemma power18_r3_2_eq : ∀ k : Fin 16, power18Expr 3 2 k = power18_r3_2 k := by decide +kernel
lemma power18_r3_3_eq : ∀ k : Fin 16, power18Expr 3 3 k = power18_r3_3 k := by decide +kernel
lemma power18_r3_4_eq : ∀ k : Fin 16, power18Expr 3 4 k = power18_r3_4 k := by decide +kernel
lemma power18_r3_5_eq : ∀ k : Fin 16, power18Expr 3 5 k = power18_r3_5 k := by decide +kernel
lemma power18_r3_6_eq : ∀ k : Fin 16, power18Expr 3 6 k = power18_r3_6 k := by decide +kernel
lemma power18_r3_7_eq : ∀ k : Fin 16, power18Expr 3 7 k = power18_r3_7 k := by decide +kernel
lemma power18_r3_8_eq : ∀ k : Fin 16, power18Expr 3 8 k = power18_r3_8 k := by decide +kernel
lemma power18_r3_9_eq : ∀ k : Fin 16, power18Expr 3 9 k = power18_r3_9 k := by decide +kernel
lemma power18_r3_10_eq : ∀ k : Fin 16, power18Expr 3 10 k = power18_r3_10 k := by decide +kernel
lemma power18_r3_11_eq : ∀ k : Fin 16, power18Expr 3 11 k = power18_r3_11 k := by decide +kernel
lemma power18_r3_12_eq : ∀ k : Fin 16, power18Expr 3 12 k = power18_r3_12 k := by decide +kernel
lemma power18_r3_13_eq : ∀ k : Fin 16, power18Expr 3 13 k = power18_r3_13 k := by decide +kernel
lemma power18_r3_14_eq : ∀ k : Fin 16, power18Expr 3 14 k = power18_r3_14 k := by decide +kernel
lemma power18_r3_15_eq : ∀ k : Fin 16, power18Expr 3 15 k = power18_r3_15 k := by decide +kernel
lemma power18_r3_eq (i k : Fin 16) : power18Expr 3 i k = power18_r3 i k := by
  fin_cases i
  · exact power18_r3_0_eq k
  · exact power18_r3_1_eq k
  · exact power18_r3_2_eq k
  · exact power18_r3_3_eq k
  · exact power18_r3_4_eq k
  · exact power18_r3_5_eq k
  · exact power18_r3_6_eq k
  · exact power18_r3_7_eq k
  · exact power18_r3_8_eq k
  · exact power18_r3_9_eq k
  · exact power18_r3_10_eq k
  · exact power18_r3_11_eq k
  · exact power18_r3_12_eq k
  · exact power18_r3_13_eq k
  · exact power18_r3_14_eq k
  · exact power18_r3_15_eq k
lemma power18_r4_0_eq : ∀ k : Fin 16, power18Expr 4 0 k = power18_r4_0 k := by decide +kernel
lemma power18_r4_1_eq : ∀ k : Fin 16, power18Expr 4 1 k = power18_r4_1 k := by decide +kernel
lemma power18_r4_2_eq : ∀ k : Fin 16, power18Expr 4 2 k = power18_r4_2 k := by decide +kernel
lemma power18_r4_3_eq : ∀ k : Fin 16, power18Expr 4 3 k = power18_r4_3 k := by decide +kernel
lemma power18_r4_4_eq : ∀ k : Fin 16, power18Expr 4 4 k = power18_r4_4 k := by decide +kernel
lemma power18_r4_5_eq : ∀ k : Fin 16, power18Expr 4 5 k = power18_r4_5 k := by decide +kernel
lemma power18_r4_6_eq : ∀ k : Fin 16, power18Expr 4 6 k = power18_r4_6 k := by decide +kernel
lemma power18_r4_7_eq : ∀ k : Fin 16, power18Expr 4 7 k = power18_r4_7 k := by decide +kernel
lemma power18_r4_8_eq : ∀ k : Fin 16, power18Expr 4 8 k = power18_r4_8 k := by decide +kernel
lemma power18_r4_9_eq : ∀ k : Fin 16, power18Expr 4 9 k = power18_r4_9 k := by decide +kernel
lemma power18_r4_10_eq : ∀ k : Fin 16, power18Expr 4 10 k = power18_r4_10 k := by decide +kernel
lemma power18_r4_11_eq : ∀ k : Fin 16, power18Expr 4 11 k = power18_r4_11 k := by decide +kernel
lemma power18_r4_12_eq : ∀ k : Fin 16, power18Expr 4 12 k = power18_r4_12 k := by decide +kernel
lemma power18_r4_13_eq : ∀ k : Fin 16, power18Expr 4 13 k = power18_r4_13 k := by decide +kernel
lemma power18_r4_14_eq : ∀ k : Fin 16, power18Expr 4 14 k = power18_r4_14 k := by decide +kernel
lemma power18_r4_15_eq : ∀ k : Fin 16, power18Expr 4 15 k = power18_r4_15 k := by decide +kernel
lemma power18_r4_eq (i k : Fin 16) : power18Expr 4 i k = power18_r4 i k := by
  fin_cases i
  · exact power18_r4_0_eq k
  · exact power18_r4_1_eq k
  · exact power18_r4_2_eq k
  · exact power18_r4_3_eq k
  · exact power18_r4_4_eq k
  · exact power18_r4_5_eq k
  · exact power18_r4_6_eq k
  · exact power18_r4_7_eq k
  · exact power18_r4_8_eq k
  · exact power18_r4_9_eq k
  · exact power18_r4_10_eq k
  · exact power18_r4_11_eq k
  · exact power18_r4_12_eq k
  · exact power18_r4_13_eq k
  · exact power18_r4_14_eq k
  · exact power18_r4_15_eq k
lemma power18_r5_0_eq : ∀ k : Fin 16, power18Expr 5 0 k = power18_r5_0 k := by decide +kernel
lemma power18_r5_1_eq : ∀ k : Fin 16, power18Expr 5 1 k = power18_r5_1 k := by decide +kernel
lemma power18_r5_2_eq : ∀ k : Fin 16, power18Expr 5 2 k = power18_r5_2 k := by decide +kernel
lemma power18_r5_3_eq : ∀ k : Fin 16, power18Expr 5 3 k = power18_r5_3 k := by decide +kernel
lemma power18_r5_4_eq : ∀ k : Fin 16, power18Expr 5 4 k = power18_r5_4 k := by decide +kernel
lemma power18_r5_5_eq : ∀ k : Fin 16, power18Expr 5 5 k = power18_r5_5 k := by decide +kernel
lemma power18_r5_6_eq : ∀ k : Fin 16, power18Expr 5 6 k = power18_r5_6 k := by decide +kernel
lemma power18_r5_7_eq : ∀ k : Fin 16, power18Expr 5 7 k = power18_r5_7 k := by decide +kernel
lemma power18_r5_8_eq : ∀ k : Fin 16, power18Expr 5 8 k = power18_r5_8 k := by decide +kernel
lemma power18_r5_9_eq : ∀ k : Fin 16, power18Expr 5 9 k = power18_r5_9 k := by decide +kernel
lemma power18_r5_10_eq : ∀ k : Fin 16, power18Expr 5 10 k = power18_r5_10 k := by decide +kernel
lemma power18_r5_11_eq : ∀ k : Fin 16, power18Expr 5 11 k = power18_r5_11 k := by decide +kernel
lemma power18_r5_12_eq : ∀ k : Fin 16, power18Expr 5 12 k = power18_r5_12 k := by decide +kernel
lemma power18_r5_13_eq : ∀ k : Fin 16, power18Expr 5 13 k = power18_r5_13 k := by decide +kernel
lemma power18_r5_14_eq : ∀ k : Fin 16, power18Expr 5 14 k = power18_r5_14 k := by decide +kernel
lemma power18_r5_15_eq : ∀ k : Fin 16, power18Expr 5 15 k = power18_r5_15 k := by decide +kernel
lemma power18_r5_eq (i k : Fin 16) : power18Expr 5 i k = power18_r5 i k := by
  fin_cases i
  · exact power18_r5_0_eq k
  · exact power18_r5_1_eq k
  · exact power18_r5_2_eq k
  · exact power18_r5_3_eq k
  · exact power18_r5_4_eq k
  · exact power18_r5_5_eq k
  · exact power18_r5_6_eq k
  · exact power18_r5_7_eq k
  · exact power18_r5_8_eq k
  · exact power18_r5_9_eq k
  · exact power18_r5_10_eq k
  · exact power18_r5_11_eq k
  · exact power18_r5_12_eq k
  · exact power18_r5_13_eq k
  · exact power18_r5_14_eq k
  · exact power18_r5_15_eq k
lemma power18_eq (j : Fin 6) (i k : Fin 16) : power18Expr j i k = power18 j i k := by
  fin_cases j
  · exact power18_r0_eq i k
  · exact power18_r1_eq i k
  · exact power18_r2_eq i k
  · exact power18_r3_eq i k
  · exact power18_r4_eq i k
  · exact power18_r5_eq i k
lemma power18_contains (j : Fin 6) (i k : Fin 16) :
    (power18 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(18:ℕ))) := by
  rw [← power18_eq]
  unfold power18Expr
  convert exp_direct_step_e (power17_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power19_r0_0_eq : ∀ k : Fin 16, power19Expr 0 0 k = power19_r0_0 k := by decide +kernel
lemma power19_r0_1_eq : ∀ k : Fin 16, power19Expr 0 1 k = power19_r0_1 k := by decide +kernel
lemma power19_r0_2_eq : ∀ k : Fin 16, power19Expr 0 2 k = power19_r0_2 k := by decide +kernel
lemma power19_r0_3_eq : ∀ k : Fin 16, power19Expr 0 3 k = power19_r0_3 k := by decide +kernel
lemma power19_r0_4_eq : ∀ k : Fin 16, power19Expr 0 4 k = power19_r0_4 k := by decide +kernel
lemma power19_r0_5_eq : ∀ k : Fin 16, power19Expr 0 5 k = power19_r0_5 k := by decide +kernel
lemma power19_r0_6_eq : ∀ k : Fin 16, power19Expr 0 6 k = power19_r0_6 k := by decide +kernel
lemma power19_r0_7_eq : ∀ k : Fin 16, power19Expr 0 7 k = power19_r0_7 k := by decide +kernel
lemma power19_r0_8_eq : ∀ k : Fin 16, power19Expr 0 8 k = power19_r0_8 k := by decide +kernel
lemma power19_r0_9_eq : ∀ k : Fin 16, power19Expr 0 9 k = power19_r0_9 k := by decide +kernel
lemma power19_r0_10_eq : ∀ k : Fin 16, power19Expr 0 10 k = power19_r0_10 k := by decide +kernel
lemma power19_r0_11_eq : ∀ k : Fin 16, power19Expr 0 11 k = power19_r0_11 k := by decide +kernel
lemma power19_r0_12_eq : ∀ k : Fin 16, power19Expr 0 12 k = power19_r0_12 k := by decide +kernel
lemma power19_r0_13_eq : ∀ k : Fin 16, power19Expr 0 13 k = power19_r0_13 k := by decide +kernel
lemma power19_r0_14_eq : ∀ k : Fin 16, power19Expr 0 14 k = power19_r0_14 k := by decide +kernel
lemma power19_r0_15_eq : ∀ k : Fin 16, power19Expr 0 15 k = power19_r0_15 k := by decide +kernel
lemma power19_r0_eq (i k : Fin 16) : power19Expr 0 i k = power19_r0 i k := by
  fin_cases i
  · exact power19_r0_0_eq k
  · exact power19_r0_1_eq k
  · exact power19_r0_2_eq k
  · exact power19_r0_3_eq k
  · exact power19_r0_4_eq k
  · exact power19_r0_5_eq k
  · exact power19_r0_6_eq k
  · exact power19_r0_7_eq k
  · exact power19_r0_8_eq k
  · exact power19_r0_9_eq k
  · exact power19_r0_10_eq k
  · exact power19_r0_11_eq k
  · exact power19_r0_12_eq k
  · exact power19_r0_13_eq k
  · exact power19_r0_14_eq k
  · exact power19_r0_15_eq k
lemma power19_r1_0_eq : ∀ k : Fin 16, power19Expr 1 0 k = power19_r1_0 k := by decide +kernel
lemma power19_r1_1_eq : ∀ k : Fin 16, power19Expr 1 1 k = power19_r1_1 k := by decide +kernel
lemma power19_r1_2_eq : ∀ k : Fin 16, power19Expr 1 2 k = power19_r1_2 k := by decide +kernel
lemma power19_r1_3_eq : ∀ k : Fin 16, power19Expr 1 3 k = power19_r1_3 k := by decide +kernel
lemma power19_r1_4_eq : ∀ k : Fin 16, power19Expr 1 4 k = power19_r1_4 k := by decide +kernel
lemma power19_r1_5_eq : ∀ k : Fin 16, power19Expr 1 5 k = power19_r1_5 k := by decide +kernel
lemma power19_r1_6_eq : ∀ k : Fin 16, power19Expr 1 6 k = power19_r1_6 k := by decide +kernel
lemma power19_r1_7_eq : ∀ k : Fin 16, power19Expr 1 7 k = power19_r1_7 k := by decide +kernel
lemma power19_r1_8_eq : ∀ k : Fin 16, power19Expr 1 8 k = power19_r1_8 k := by decide +kernel
lemma power19_r1_9_eq : ∀ k : Fin 16, power19Expr 1 9 k = power19_r1_9 k := by decide +kernel
lemma power19_r1_10_eq : ∀ k : Fin 16, power19Expr 1 10 k = power19_r1_10 k := by decide +kernel
lemma power19_r1_11_eq : ∀ k : Fin 16, power19Expr 1 11 k = power19_r1_11 k := by decide +kernel
lemma power19_r1_12_eq : ∀ k : Fin 16, power19Expr 1 12 k = power19_r1_12 k := by decide +kernel
lemma power19_r1_13_eq : ∀ k : Fin 16, power19Expr 1 13 k = power19_r1_13 k := by decide +kernel
lemma power19_r1_14_eq : ∀ k : Fin 16, power19Expr 1 14 k = power19_r1_14 k := by decide +kernel
lemma power19_r1_15_eq : ∀ k : Fin 16, power19Expr 1 15 k = power19_r1_15 k := by decide +kernel
lemma power19_r1_eq (i k : Fin 16) : power19Expr 1 i k = power19_r1 i k := by
  fin_cases i
  · exact power19_r1_0_eq k
  · exact power19_r1_1_eq k
  · exact power19_r1_2_eq k
  · exact power19_r1_3_eq k
  · exact power19_r1_4_eq k
  · exact power19_r1_5_eq k
  · exact power19_r1_6_eq k
  · exact power19_r1_7_eq k
  · exact power19_r1_8_eq k
  · exact power19_r1_9_eq k
  · exact power19_r1_10_eq k
  · exact power19_r1_11_eq k
  · exact power19_r1_12_eq k
  · exact power19_r1_13_eq k
  · exact power19_r1_14_eq k
  · exact power19_r1_15_eq k
lemma power19_r2_0_eq : ∀ k : Fin 16, power19Expr 2 0 k = power19_r2_0 k := by decide +kernel
lemma power19_r2_1_eq : ∀ k : Fin 16, power19Expr 2 1 k = power19_r2_1 k := by decide +kernel
lemma power19_r2_2_eq : ∀ k : Fin 16, power19Expr 2 2 k = power19_r2_2 k := by decide +kernel
lemma power19_r2_3_eq : ∀ k : Fin 16, power19Expr 2 3 k = power19_r2_3 k := by decide +kernel
lemma power19_r2_4_eq : ∀ k : Fin 16, power19Expr 2 4 k = power19_r2_4 k := by decide +kernel
lemma power19_r2_5_eq : ∀ k : Fin 16, power19Expr 2 5 k = power19_r2_5 k := by decide +kernel
lemma power19_r2_6_eq : ∀ k : Fin 16, power19Expr 2 6 k = power19_r2_6 k := by decide +kernel
lemma power19_r2_7_eq : ∀ k : Fin 16, power19Expr 2 7 k = power19_r2_7 k := by decide +kernel
lemma power19_r2_8_eq : ∀ k : Fin 16, power19Expr 2 8 k = power19_r2_8 k := by decide +kernel
lemma power19_r2_9_eq : ∀ k : Fin 16, power19Expr 2 9 k = power19_r2_9 k := by decide +kernel
lemma power19_r2_10_eq : ∀ k : Fin 16, power19Expr 2 10 k = power19_r2_10 k := by decide +kernel
lemma power19_r2_11_eq : ∀ k : Fin 16, power19Expr 2 11 k = power19_r2_11 k := by decide +kernel
lemma power19_r2_12_eq : ∀ k : Fin 16, power19Expr 2 12 k = power19_r2_12 k := by decide +kernel
lemma power19_r2_13_eq : ∀ k : Fin 16, power19Expr 2 13 k = power19_r2_13 k := by decide +kernel
lemma power19_r2_14_eq : ∀ k : Fin 16, power19Expr 2 14 k = power19_r2_14 k := by decide +kernel
lemma power19_r2_15_eq : ∀ k : Fin 16, power19Expr 2 15 k = power19_r2_15 k := by decide +kernel
lemma power19_r2_eq (i k : Fin 16) : power19Expr 2 i k = power19_r2 i k := by
  fin_cases i
  · exact power19_r2_0_eq k
  · exact power19_r2_1_eq k
  · exact power19_r2_2_eq k
  · exact power19_r2_3_eq k
  · exact power19_r2_4_eq k
  · exact power19_r2_5_eq k
  · exact power19_r2_6_eq k
  · exact power19_r2_7_eq k
  · exact power19_r2_8_eq k
  · exact power19_r2_9_eq k
  · exact power19_r2_10_eq k
  · exact power19_r2_11_eq k
  · exact power19_r2_12_eq k
  · exact power19_r2_13_eq k
  · exact power19_r2_14_eq k
  · exact power19_r2_15_eq k
lemma power19_r3_0_eq : ∀ k : Fin 16, power19Expr 3 0 k = power19_r3_0 k := by decide +kernel
lemma power19_r3_1_eq : ∀ k : Fin 16, power19Expr 3 1 k = power19_r3_1 k := by decide +kernel
lemma power19_r3_2_eq : ∀ k : Fin 16, power19Expr 3 2 k = power19_r3_2 k := by decide +kernel
lemma power19_r3_3_eq : ∀ k : Fin 16, power19Expr 3 3 k = power19_r3_3 k := by decide +kernel
lemma power19_r3_4_eq : ∀ k : Fin 16, power19Expr 3 4 k = power19_r3_4 k := by decide +kernel
lemma power19_r3_5_eq : ∀ k : Fin 16, power19Expr 3 5 k = power19_r3_5 k := by decide +kernel
lemma power19_r3_6_eq : ∀ k : Fin 16, power19Expr 3 6 k = power19_r3_6 k := by decide +kernel
lemma power19_r3_7_eq : ∀ k : Fin 16, power19Expr 3 7 k = power19_r3_7 k := by decide +kernel
lemma power19_r3_8_eq : ∀ k : Fin 16, power19Expr 3 8 k = power19_r3_8 k := by decide +kernel
lemma power19_r3_9_eq : ∀ k : Fin 16, power19Expr 3 9 k = power19_r3_9 k := by decide +kernel
lemma power19_r3_10_eq : ∀ k : Fin 16, power19Expr 3 10 k = power19_r3_10 k := by decide +kernel
lemma power19_r3_11_eq : ∀ k : Fin 16, power19Expr 3 11 k = power19_r3_11 k := by decide +kernel
lemma power19_r3_12_eq : ∀ k : Fin 16, power19Expr 3 12 k = power19_r3_12 k := by decide +kernel
lemma power19_r3_13_eq : ∀ k : Fin 16, power19Expr 3 13 k = power19_r3_13 k := by decide +kernel
lemma power19_r3_14_eq : ∀ k : Fin 16, power19Expr 3 14 k = power19_r3_14 k := by decide +kernel
lemma power19_r3_15_eq : ∀ k : Fin 16, power19Expr 3 15 k = power19_r3_15 k := by decide +kernel
lemma power19_r3_eq (i k : Fin 16) : power19Expr 3 i k = power19_r3 i k := by
  fin_cases i
  · exact power19_r3_0_eq k
  · exact power19_r3_1_eq k
  · exact power19_r3_2_eq k
  · exact power19_r3_3_eq k
  · exact power19_r3_4_eq k
  · exact power19_r3_5_eq k
  · exact power19_r3_6_eq k
  · exact power19_r3_7_eq k
  · exact power19_r3_8_eq k
  · exact power19_r3_9_eq k
  · exact power19_r3_10_eq k
  · exact power19_r3_11_eq k
  · exact power19_r3_12_eq k
  · exact power19_r3_13_eq k
  · exact power19_r3_14_eq k
  · exact power19_r3_15_eq k
lemma power19_r4_0_eq : ∀ k : Fin 16, power19Expr 4 0 k = power19_r4_0 k := by decide +kernel
lemma power19_r4_1_eq : ∀ k : Fin 16, power19Expr 4 1 k = power19_r4_1 k := by decide +kernel
lemma power19_r4_2_eq : ∀ k : Fin 16, power19Expr 4 2 k = power19_r4_2 k := by decide +kernel
lemma power19_r4_3_eq : ∀ k : Fin 16, power19Expr 4 3 k = power19_r4_3 k := by decide +kernel
lemma power19_r4_4_eq : ∀ k : Fin 16, power19Expr 4 4 k = power19_r4_4 k := by decide +kernel
lemma power19_r4_5_eq : ∀ k : Fin 16, power19Expr 4 5 k = power19_r4_5 k := by decide +kernel
lemma power19_r4_6_eq : ∀ k : Fin 16, power19Expr 4 6 k = power19_r4_6 k := by decide +kernel
lemma power19_r4_7_eq : ∀ k : Fin 16, power19Expr 4 7 k = power19_r4_7 k := by decide +kernel
lemma power19_r4_8_eq : ∀ k : Fin 16, power19Expr 4 8 k = power19_r4_8 k := by decide +kernel
lemma power19_r4_9_eq : ∀ k : Fin 16, power19Expr 4 9 k = power19_r4_9 k := by decide +kernel
lemma power19_r4_10_eq : ∀ k : Fin 16, power19Expr 4 10 k = power19_r4_10 k := by decide +kernel
lemma power19_r4_11_eq : ∀ k : Fin 16, power19Expr 4 11 k = power19_r4_11 k := by decide +kernel
lemma power19_r4_12_eq : ∀ k : Fin 16, power19Expr 4 12 k = power19_r4_12 k := by decide +kernel
lemma power19_r4_13_eq : ∀ k : Fin 16, power19Expr 4 13 k = power19_r4_13 k := by decide +kernel
lemma power19_r4_14_eq : ∀ k : Fin 16, power19Expr 4 14 k = power19_r4_14 k := by decide +kernel
lemma power19_r4_15_eq : ∀ k : Fin 16, power19Expr 4 15 k = power19_r4_15 k := by decide +kernel
lemma power19_r4_eq (i k : Fin 16) : power19Expr 4 i k = power19_r4 i k := by
  fin_cases i
  · exact power19_r4_0_eq k
  · exact power19_r4_1_eq k
  · exact power19_r4_2_eq k
  · exact power19_r4_3_eq k
  · exact power19_r4_4_eq k
  · exact power19_r4_5_eq k
  · exact power19_r4_6_eq k
  · exact power19_r4_7_eq k
  · exact power19_r4_8_eq k
  · exact power19_r4_9_eq k
  · exact power19_r4_10_eq k
  · exact power19_r4_11_eq k
  · exact power19_r4_12_eq k
  · exact power19_r4_13_eq k
  · exact power19_r4_14_eq k
  · exact power19_r4_15_eq k
lemma power19_r5_0_eq : ∀ k : Fin 16, power19Expr 5 0 k = power19_r5_0 k := by decide +kernel
lemma power19_r5_1_eq : ∀ k : Fin 16, power19Expr 5 1 k = power19_r5_1 k := by decide +kernel
lemma power19_r5_2_eq : ∀ k : Fin 16, power19Expr 5 2 k = power19_r5_2 k := by decide +kernel
lemma power19_r5_3_eq : ∀ k : Fin 16, power19Expr 5 3 k = power19_r5_3 k := by decide +kernel
lemma power19_r5_4_eq : ∀ k : Fin 16, power19Expr 5 4 k = power19_r5_4 k := by decide +kernel
lemma power19_r5_5_eq : ∀ k : Fin 16, power19Expr 5 5 k = power19_r5_5 k := by decide +kernel
lemma power19_r5_6_eq : ∀ k : Fin 16, power19Expr 5 6 k = power19_r5_6 k := by decide +kernel
lemma power19_r5_7_eq : ∀ k : Fin 16, power19Expr 5 7 k = power19_r5_7 k := by decide +kernel
lemma power19_r5_8_eq : ∀ k : Fin 16, power19Expr 5 8 k = power19_r5_8 k := by decide +kernel
lemma power19_r5_9_eq : ∀ k : Fin 16, power19Expr 5 9 k = power19_r5_9 k := by decide +kernel
lemma power19_r5_10_eq : ∀ k : Fin 16, power19Expr 5 10 k = power19_r5_10 k := by decide +kernel
lemma power19_r5_11_eq : ∀ k : Fin 16, power19Expr 5 11 k = power19_r5_11 k := by decide +kernel
lemma power19_r5_12_eq : ∀ k : Fin 16, power19Expr 5 12 k = power19_r5_12 k := by decide +kernel
lemma power19_r5_13_eq : ∀ k : Fin 16, power19Expr 5 13 k = power19_r5_13 k := by decide +kernel
lemma power19_r5_14_eq : ∀ k : Fin 16, power19Expr 5 14 k = power19_r5_14 k := by decide +kernel
lemma power19_r5_15_eq : ∀ k : Fin 16, power19Expr 5 15 k = power19_r5_15 k := by decide +kernel
lemma power19_r5_eq (i k : Fin 16) : power19Expr 5 i k = power19_r5 i k := by
  fin_cases i
  · exact power19_r5_0_eq k
  · exact power19_r5_1_eq k
  · exact power19_r5_2_eq k
  · exact power19_r5_3_eq k
  · exact power19_r5_4_eq k
  · exact power19_r5_5_eq k
  · exact power19_r5_6_eq k
  · exact power19_r5_7_eq k
  · exact power19_r5_8_eq k
  · exact power19_r5_9_eq k
  · exact power19_r5_10_eq k
  · exact power19_r5_11_eq k
  · exact power19_r5_12_eq k
  · exact power19_r5_13_eq k
  · exact power19_r5_14_eq k
  · exact power19_r5_15_eq k
lemma power19_eq (j : Fin 6) (i k : Fin 16) : power19Expr j i k = power19 j i k := by
  fin_cases j
  · exact power19_r0_eq i k
  · exact power19_r1_eq i k
  · exact power19_r2_eq i k
  · exact power19_r3_eq i k
  · exact power19_r4_eq i k
  · exact power19_r5_eq i k
lemma power19_contains (j : Fin 6) (i k : Fin 16) :
    (power19 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(19:ℕ))) := by
  rw [← power19_eq]
  unfold power19Expr
  convert exp_direct_step_e (power18_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power20_r0_0_eq : ∀ k : Fin 16, power20Expr 0 0 k = power20_r0_0 k := by decide +kernel
lemma power20_r0_1_eq : ∀ k : Fin 16, power20Expr 0 1 k = power20_r0_1 k := by decide +kernel
lemma power20_r0_2_eq : ∀ k : Fin 16, power20Expr 0 2 k = power20_r0_2 k := by decide +kernel
lemma power20_r0_3_eq : ∀ k : Fin 16, power20Expr 0 3 k = power20_r0_3 k := by decide +kernel
lemma power20_r0_4_eq : ∀ k : Fin 16, power20Expr 0 4 k = power20_r0_4 k := by decide +kernel
lemma power20_r0_5_eq : ∀ k : Fin 16, power20Expr 0 5 k = power20_r0_5 k := by decide +kernel
lemma power20_r0_6_eq : ∀ k : Fin 16, power20Expr 0 6 k = power20_r0_6 k := by decide +kernel
lemma power20_r0_7_eq : ∀ k : Fin 16, power20Expr 0 7 k = power20_r0_7 k := by decide +kernel
lemma power20_r0_8_eq : ∀ k : Fin 16, power20Expr 0 8 k = power20_r0_8 k := by decide +kernel
lemma power20_r0_9_eq : ∀ k : Fin 16, power20Expr 0 9 k = power20_r0_9 k := by decide +kernel
lemma power20_r0_10_eq : ∀ k : Fin 16, power20Expr 0 10 k = power20_r0_10 k := by decide +kernel
lemma power20_r0_11_eq : ∀ k : Fin 16, power20Expr 0 11 k = power20_r0_11 k := by decide +kernel
lemma power20_r0_12_eq : ∀ k : Fin 16, power20Expr 0 12 k = power20_r0_12 k := by decide +kernel
lemma power20_r0_13_eq : ∀ k : Fin 16, power20Expr 0 13 k = power20_r0_13 k := by decide +kernel
lemma power20_r0_14_eq : ∀ k : Fin 16, power20Expr 0 14 k = power20_r0_14 k := by decide +kernel
lemma power20_r0_15_eq : ∀ k : Fin 16, power20Expr 0 15 k = power20_r0_15 k := by decide +kernel
lemma power20_r0_eq (i k : Fin 16) : power20Expr 0 i k = power20_r0 i k := by
  fin_cases i
  · exact power20_r0_0_eq k
  · exact power20_r0_1_eq k
  · exact power20_r0_2_eq k
  · exact power20_r0_3_eq k
  · exact power20_r0_4_eq k
  · exact power20_r0_5_eq k
  · exact power20_r0_6_eq k
  · exact power20_r0_7_eq k
  · exact power20_r0_8_eq k
  · exact power20_r0_9_eq k
  · exact power20_r0_10_eq k
  · exact power20_r0_11_eq k
  · exact power20_r0_12_eq k
  · exact power20_r0_13_eq k
  · exact power20_r0_14_eq k
  · exact power20_r0_15_eq k
lemma power20_r1_0_eq : ∀ k : Fin 16, power20Expr 1 0 k = power20_r1_0 k := by decide +kernel
lemma power20_r1_1_eq : ∀ k : Fin 16, power20Expr 1 1 k = power20_r1_1 k := by decide +kernel
lemma power20_r1_2_eq : ∀ k : Fin 16, power20Expr 1 2 k = power20_r1_2 k := by decide +kernel
lemma power20_r1_3_eq : ∀ k : Fin 16, power20Expr 1 3 k = power20_r1_3 k := by decide +kernel
lemma power20_r1_4_eq : ∀ k : Fin 16, power20Expr 1 4 k = power20_r1_4 k := by decide +kernel
lemma power20_r1_5_eq : ∀ k : Fin 16, power20Expr 1 5 k = power20_r1_5 k := by decide +kernel
lemma power20_r1_6_eq : ∀ k : Fin 16, power20Expr 1 6 k = power20_r1_6 k := by decide +kernel
lemma power20_r1_7_eq : ∀ k : Fin 16, power20Expr 1 7 k = power20_r1_7 k := by decide +kernel
lemma power20_r1_8_eq : ∀ k : Fin 16, power20Expr 1 8 k = power20_r1_8 k := by decide +kernel
lemma power20_r1_9_eq : ∀ k : Fin 16, power20Expr 1 9 k = power20_r1_9 k := by decide +kernel
lemma power20_r1_10_eq : ∀ k : Fin 16, power20Expr 1 10 k = power20_r1_10 k := by decide +kernel
lemma power20_r1_11_eq : ∀ k : Fin 16, power20Expr 1 11 k = power20_r1_11 k := by decide +kernel
lemma power20_r1_12_eq : ∀ k : Fin 16, power20Expr 1 12 k = power20_r1_12 k := by decide +kernel
lemma power20_r1_13_eq : ∀ k : Fin 16, power20Expr 1 13 k = power20_r1_13 k := by decide +kernel
lemma power20_r1_14_eq : ∀ k : Fin 16, power20Expr 1 14 k = power20_r1_14 k := by decide +kernel
lemma power20_r1_15_eq : ∀ k : Fin 16, power20Expr 1 15 k = power20_r1_15 k := by decide +kernel
lemma power20_r1_eq (i k : Fin 16) : power20Expr 1 i k = power20_r1 i k := by
  fin_cases i
  · exact power20_r1_0_eq k
  · exact power20_r1_1_eq k
  · exact power20_r1_2_eq k
  · exact power20_r1_3_eq k
  · exact power20_r1_4_eq k
  · exact power20_r1_5_eq k
  · exact power20_r1_6_eq k
  · exact power20_r1_7_eq k
  · exact power20_r1_8_eq k
  · exact power20_r1_9_eq k
  · exact power20_r1_10_eq k
  · exact power20_r1_11_eq k
  · exact power20_r1_12_eq k
  · exact power20_r1_13_eq k
  · exact power20_r1_14_eq k
  · exact power20_r1_15_eq k
lemma power20_r2_0_eq : ∀ k : Fin 16, power20Expr 2 0 k = power20_r2_0 k := by decide +kernel
lemma power20_r2_1_eq : ∀ k : Fin 16, power20Expr 2 1 k = power20_r2_1 k := by decide +kernel
lemma power20_r2_2_eq : ∀ k : Fin 16, power20Expr 2 2 k = power20_r2_2 k := by decide +kernel
lemma power20_r2_3_eq : ∀ k : Fin 16, power20Expr 2 3 k = power20_r2_3 k := by decide +kernel
lemma power20_r2_4_eq : ∀ k : Fin 16, power20Expr 2 4 k = power20_r2_4 k := by decide +kernel
lemma power20_r2_5_eq : ∀ k : Fin 16, power20Expr 2 5 k = power20_r2_5 k := by decide +kernel
lemma power20_r2_6_eq : ∀ k : Fin 16, power20Expr 2 6 k = power20_r2_6 k := by decide +kernel
lemma power20_r2_7_eq : ∀ k : Fin 16, power20Expr 2 7 k = power20_r2_7 k := by decide +kernel
lemma power20_r2_8_eq : ∀ k : Fin 16, power20Expr 2 8 k = power20_r2_8 k := by decide +kernel
lemma power20_r2_9_eq : ∀ k : Fin 16, power20Expr 2 9 k = power20_r2_9 k := by decide +kernel
lemma power20_r2_10_eq : ∀ k : Fin 16, power20Expr 2 10 k = power20_r2_10 k := by decide +kernel
lemma power20_r2_11_eq : ∀ k : Fin 16, power20Expr 2 11 k = power20_r2_11 k := by decide +kernel
lemma power20_r2_12_eq : ∀ k : Fin 16, power20Expr 2 12 k = power20_r2_12 k := by decide +kernel
lemma power20_r2_13_eq : ∀ k : Fin 16, power20Expr 2 13 k = power20_r2_13 k := by decide +kernel
lemma power20_r2_14_eq : ∀ k : Fin 16, power20Expr 2 14 k = power20_r2_14 k := by decide +kernel
lemma power20_r2_15_eq : ∀ k : Fin 16, power20Expr 2 15 k = power20_r2_15 k := by decide +kernel
lemma power20_r2_eq (i k : Fin 16) : power20Expr 2 i k = power20_r2 i k := by
  fin_cases i
  · exact power20_r2_0_eq k
  · exact power20_r2_1_eq k
  · exact power20_r2_2_eq k
  · exact power20_r2_3_eq k
  · exact power20_r2_4_eq k
  · exact power20_r2_5_eq k
  · exact power20_r2_6_eq k
  · exact power20_r2_7_eq k
  · exact power20_r2_8_eq k
  · exact power20_r2_9_eq k
  · exact power20_r2_10_eq k
  · exact power20_r2_11_eq k
  · exact power20_r2_12_eq k
  · exact power20_r2_13_eq k
  · exact power20_r2_14_eq k
  · exact power20_r2_15_eq k
lemma power20_r3_0_eq : ∀ k : Fin 16, power20Expr 3 0 k = power20_r3_0 k := by decide +kernel
lemma power20_r3_1_eq : ∀ k : Fin 16, power20Expr 3 1 k = power20_r3_1 k := by decide +kernel
lemma power20_r3_2_eq : ∀ k : Fin 16, power20Expr 3 2 k = power20_r3_2 k := by decide +kernel
lemma power20_r3_3_eq : ∀ k : Fin 16, power20Expr 3 3 k = power20_r3_3 k := by decide +kernel
lemma power20_r3_4_eq : ∀ k : Fin 16, power20Expr 3 4 k = power20_r3_4 k := by decide +kernel
lemma power20_r3_5_eq : ∀ k : Fin 16, power20Expr 3 5 k = power20_r3_5 k := by decide +kernel
lemma power20_r3_6_eq : ∀ k : Fin 16, power20Expr 3 6 k = power20_r3_6 k := by decide +kernel
lemma power20_r3_7_eq : ∀ k : Fin 16, power20Expr 3 7 k = power20_r3_7 k := by decide +kernel
lemma power20_r3_8_eq : ∀ k : Fin 16, power20Expr 3 8 k = power20_r3_8 k := by decide +kernel
lemma power20_r3_9_eq : ∀ k : Fin 16, power20Expr 3 9 k = power20_r3_9 k := by decide +kernel
lemma power20_r3_10_eq : ∀ k : Fin 16, power20Expr 3 10 k = power20_r3_10 k := by decide +kernel
lemma power20_r3_11_eq : ∀ k : Fin 16, power20Expr 3 11 k = power20_r3_11 k := by decide +kernel
lemma power20_r3_12_eq : ∀ k : Fin 16, power20Expr 3 12 k = power20_r3_12 k := by decide +kernel
lemma power20_r3_13_eq : ∀ k : Fin 16, power20Expr 3 13 k = power20_r3_13 k := by decide +kernel
lemma power20_r3_14_eq : ∀ k : Fin 16, power20Expr 3 14 k = power20_r3_14 k := by decide +kernel
lemma power20_r3_15_eq : ∀ k : Fin 16, power20Expr 3 15 k = power20_r3_15 k := by decide +kernel
lemma power20_r3_eq (i k : Fin 16) : power20Expr 3 i k = power20_r3 i k := by
  fin_cases i
  · exact power20_r3_0_eq k
  · exact power20_r3_1_eq k
  · exact power20_r3_2_eq k
  · exact power20_r3_3_eq k
  · exact power20_r3_4_eq k
  · exact power20_r3_5_eq k
  · exact power20_r3_6_eq k
  · exact power20_r3_7_eq k
  · exact power20_r3_8_eq k
  · exact power20_r3_9_eq k
  · exact power20_r3_10_eq k
  · exact power20_r3_11_eq k
  · exact power20_r3_12_eq k
  · exact power20_r3_13_eq k
  · exact power20_r3_14_eq k
  · exact power20_r3_15_eq k
lemma power20_r4_0_eq : ∀ k : Fin 16, power20Expr 4 0 k = power20_r4_0 k := by decide +kernel
lemma power20_r4_1_eq : ∀ k : Fin 16, power20Expr 4 1 k = power20_r4_1 k := by decide +kernel
lemma power20_r4_2_eq : ∀ k : Fin 16, power20Expr 4 2 k = power20_r4_2 k := by decide +kernel
lemma power20_r4_3_eq : ∀ k : Fin 16, power20Expr 4 3 k = power20_r4_3 k := by decide +kernel
lemma power20_r4_4_eq : ∀ k : Fin 16, power20Expr 4 4 k = power20_r4_4 k := by decide +kernel
lemma power20_r4_5_eq : ∀ k : Fin 16, power20Expr 4 5 k = power20_r4_5 k := by decide +kernel
lemma power20_r4_6_eq : ∀ k : Fin 16, power20Expr 4 6 k = power20_r4_6 k := by decide +kernel
lemma power20_r4_7_eq : ∀ k : Fin 16, power20Expr 4 7 k = power20_r4_7 k := by decide +kernel
lemma power20_r4_8_eq : ∀ k : Fin 16, power20Expr 4 8 k = power20_r4_8 k := by decide +kernel
lemma power20_r4_9_eq : ∀ k : Fin 16, power20Expr 4 9 k = power20_r4_9 k := by decide +kernel
lemma power20_r4_10_eq : ∀ k : Fin 16, power20Expr 4 10 k = power20_r4_10 k := by decide +kernel
lemma power20_r4_11_eq : ∀ k : Fin 16, power20Expr 4 11 k = power20_r4_11 k := by decide +kernel
lemma power20_r4_12_eq : ∀ k : Fin 16, power20Expr 4 12 k = power20_r4_12 k := by decide +kernel
lemma power20_r4_13_eq : ∀ k : Fin 16, power20Expr 4 13 k = power20_r4_13 k := by decide +kernel
lemma power20_r4_14_eq : ∀ k : Fin 16, power20Expr 4 14 k = power20_r4_14 k := by decide +kernel
lemma power20_r4_15_eq : ∀ k : Fin 16, power20Expr 4 15 k = power20_r4_15 k := by decide +kernel
lemma power20_r4_eq (i k : Fin 16) : power20Expr 4 i k = power20_r4 i k := by
  fin_cases i
  · exact power20_r4_0_eq k
  · exact power20_r4_1_eq k
  · exact power20_r4_2_eq k
  · exact power20_r4_3_eq k
  · exact power20_r4_4_eq k
  · exact power20_r4_5_eq k
  · exact power20_r4_6_eq k
  · exact power20_r4_7_eq k
  · exact power20_r4_8_eq k
  · exact power20_r4_9_eq k
  · exact power20_r4_10_eq k
  · exact power20_r4_11_eq k
  · exact power20_r4_12_eq k
  · exact power20_r4_13_eq k
  · exact power20_r4_14_eq k
  · exact power20_r4_15_eq k
lemma power20_r5_0_eq : ∀ k : Fin 16, power20Expr 5 0 k = power20_r5_0 k := by decide +kernel
lemma power20_r5_1_eq : ∀ k : Fin 16, power20Expr 5 1 k = power20_r5_1 k := by decide +kernel
lemma power20_r5_2_eq : ∀ k : Fin 16, power20Expr 5 2 k = power20_r5_2 k := by decide +kernel
lemma power20_r5_3_eq : ∀ k : Fin 16, power20Expr 5 3 k = power20_r5_3 k := by decide +kernel
lemma power20_r5_4_eq : ∀ k : Fin 16, power20Expr 5 4 k = power20_r5_4 k := by decide +kernel
lemma power20_r5_5_eq : ∀ k : Fin 16, power20Expr 5 5 k = power20_r5_5 k := by decide +kernel
lemma power20_r5_6_eq : ∀ k : Fin 16, power20Expr 5 6 k = power20_r5_6 k := by decide +kernel
lemma power20_r5_7_eq : ∀ k : Fin 16, power20Expr 5 7 k = power20_r5_7 k := by decide +kernel
lemma power20_r5_8_eq : ∀ k : Fin 16, power20Expr 5 8 k = power20_r5_8 k := by decide +kernel
lemma power20_r5_9_eq : ∀ k : Fin 16, power20Expr 5 9 k = power20_r5_9 k := by decide +kernel
lemma power20_r5_10_eq : ∀ k : Fin 16, power20Expr 5 10 k = power20_r5_10 k := by decide +kernel
lemma power20_r5_11_eq : ∀ k : Fin 16, power20Expr 5 11 k = power20_r5_11 k := by decide +kernel
lemma power20_r5_12_eq : ∀ k : Fin 16, power20Expr 5 12 k = power20_r5_12 k := by decide +kernel
lemma power20_r5_13_eq : ∀ k : Fin 16, power20Expr 5 13 k = power20_r5_13 k := by decide +kernel
lemma power20_r5_14_eq : ∀ k : Fin 16, power20Expr 5 14 k = power20_r5_14 k := by decide +kernel
lemma power20_r5_15_eq : ∀ k : Fin 16, power20Expr 5 15 k = power20_r5_15 k := by decide +kernel
lemma power20_r5_eq (i k : Fin 16) : power20Expr 5 i k = power20_r5 i k := by
  fin_cases i
  · exact power20_r5_0_eq k
  · exact power20_r5_1_eq k
  · exact power20_r5_2_eq k
  · exact power20_r5_3_eq k
  · exact power20_r5_4_eq k
  · exact power20_r5_5_eq k
  · exact power20_r5_6_eq k
  · exact power20_r5_7_eq k
  · exact power20_r5_8_eq k
  · exact power20_r5_9_eq k
  · exact power20_r5_10_eq k
  · exact power20_r5_11_eq k
  · exact power20_r5_12_eq k
  · exact power20_r5_13_eq k
  · exact power20_r5_14_eq k
  · exact power20_r5_15_eq k
lemma power20_eq (j : Fin 6) (i k : Fin 16) : power20Expr j i k = power20 j i k := by
  fin_cases j
  · exact power20_r0_eq i k
  · exact power20_r1_eq i k
  · exact power20_r2_eq i k
  · exact power20_r3_eq i k
  · exact power20_r4_eq i k
  · exact power20_r5_eq i k
lemma power20_contains (j : Fin 6) (i k : Fin 16) :
    (power20 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(20:ℕ))) := by
  rw [← power20_eq]
  unfold power20Expr
  convert exp_direct_step_e (power19_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Powers30
attribute [-instance] _root_.OAI.SharpPlanar.IntegerIntervals.instDecidableSqNormCheck
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma power21_r0_0_eq : ∀ k : Fin 16, power21Expr 0 0 k = power21_r0_0 k := by decide +kernel
lemma power21_r0_1_eq : ∀ k : Fin 16, power21Expr 0 1 k = power21_r0_1 k := by decide +kernel
lemma power21_r0_2_eq : ∀ k : Fin 16, power21Expr 0 2 k = power21_r0_2 k := by decide +kernel
lemma power21_r0_3_eq : ∀ k : Fin 16, power21Expr 0 3 k = power21_r0_3 k := by decide +kernel
lemma power21_r0_4_eq : ∀ k : Fin 16, power21Expr 0 4 k = power21_r0_4 k := by decide +kernel
lemma power21_r0_5_eq : ∀ k : Fin 16, power21Expr 0 5 k = power21_r0_5 k := by decide +kernel
lemma power21_r0_6_eq : ∀ k : Fin 16, power21Expr 0 6 k = power21_r0_6 k := by decide +kernel
lemma power21_r0_7_eq : ∀ k : Fin 16, power21Expr 0 7 k = power21_r0_7 k := by decide +kernel
lemma power21_r0_8_eq : ∀ k : Fin 16, power21Expr 0 8 k = power21_r0_8 k := by decide +kernel
lemma power21_r0_9_eq : ∀ k : Fin 16, power21Expr 0 9 k = power21_r0_9 k := by decide +kernel
lemma power21_r0_10_eq : ∀ k : Fin 16, power21Expr 0 10 k = power21_r0_10 k := by decide +kernel
lemma power21_r0_11_eq : ∀ k : Fin 16, power21Expr 0 11 k = power21_r0_11 k := by decide +kernel
lemma power21_r0_12_eq : ∀ k : Fin 16, power21Expr 0 12 k = power21_r0_12 k := by decide +kernel
lemma power21_r0_13_eq : ∀ k : Fin 16, power21Expr 0 13 k = power21_r0_13 k := by decide +kernel
lemma power21_r0_14_eq : ∀ k : Fin 16, power21Expr 0 14 k = power21_r0_14 k := by decide +kernel
lemma power21_r0_15_eq : ∀ k : Fin 16, power21Expr 0 15 k = power21_r0_15 k := by decide +kernel
lemma power21_r0_eq (i k : Fin 16) : power21Expr 0 i k = power21_r0 i k := by
  fin_cases i
  · exact power21_r0_0_eq k
  · exact power21_r0_1_eq k
  · exact power21_r0_2_eq k
  · exact power21_r0_3_eq k
  · exact power21_r0_4_eq k
  · exact power21_r0_5_eq k
  · exact power21_r0_6_eq k
  · exact power21_r0_7_eq k
  · exact power21_r0_8_eq k
  · exact power21_r0_9_eq k
  · exact power21_r0_10_eq k
  · exact power21_r0_11_eq k
  · exact power21_r0_12_eq k
  · exact power21_r0_13_eq k
  · exact power21_r0_14_eq k
  · exact power21_r0_15_eq k
lemma power21_r1_0_eq : ∀ k : Fin 16, power21Expr 1 0 k = power21_r1_0 k := by decide +kernel
lemma power21_r1_1_eq : ∀ k : Fin 16, power21Expr 1 1 k = power21_r1_1 k := by decide +kernel
lemma power21_r1_2_eq : ∀ k : Fin 16, power21Expr 1 2 k = power21_r1_2 k := by decide +kernel
lemma power21_r1_3_eq : ∀ k : Fin 16, power21Expr 1 3 k = power21_r1_3 k := by decide +kernel
lemma power21_r1_4_eq : ∀ k : Fin 16, power21Expr 1 4 k = power21_r1_4 k := by decide +kernel
lemma power21_r1_5_eq : ∀ k : Fin 16, power21Expr 1 5 k = power21_r1_5 k := by decide +kernel
lemma power21_r1_6_eq : ∀ k : Fin 16, power21Expr 1 6 k = power21_r1_6 k := by decide +kernel
lemma power21_r1_7_eq : ∀ k : Fin 16, power21Expr 1 7 k = power21_r1_7 k := by decide +kernel
lemma power21_r1_8_eq : ∀ k : Fin 16, power21Expr 1 8 k = power21_r1_8 k := by decide +kernel
lemma power21_r1_9_eq : ∀ k : Fin 16, power21Expr 1 9 k = power21_r1_9 k := by decide +kernel
lemma power21_r1_10_eq : ∀ k : Fin 16, power21Expr 1 10 k = power21_r1_10 k := by decide +kernel
lemma power21_r1_11_eq : ∀ k : Fin 16, power21Expr 1 11 k = power21_r1_11 k := by decide +kernel
lemma power21_r1_12_eq : ∀ k : Fin 16, power21Expr 1 12 k = power21_r1_12 k := by decide +kernel
lemma power21_r1_13_eq : ∀ k : Fin 16, power21Expr 1 13 k = power21_r1_13 k := by decide +kernel
lemma power21_r1_14_eq : ∀ k : Fin 16, power21Expr 1 14 k = power21_r1_14 k := by decide +kernel
lemma power21_r1_15_eq : ∀ k : Fin 16, power21Expr 1 15 k = power21_r1_15 k := by decide +kernel
lemma power21_r1_eq (i k : Fin 16) : power21Expr 1 i k = power21_r1 i k := by
  fin_cases i
  · exact power21_r1_0_eq k
  · exact power21_r1_1_eq k
  · exact power21_r1_2_eq k
  · exact power21_r1_3_eq k
  · exact power21_r1_4_eq k
  · exact power21_r1_5_eq k
  · exact power21_r1_6_eq k
  · exact power21_r1_7_eq k
  · exact power21_r1_8_eq k
  · exact power21_r1_9_eq k
  · exact power21_r1_10_eq k
  · exact power21_r1_11_eq k
  · exact power21_r1_12_eq k
  · exact power21_r1_13_eq k
  · exact power21_r1_14_eq k
  · exact power21_r1_15_eq k
lemma power21_r2_0_eq : ∀ k : Fin 16, power21Expr 2 0 k = power21_r2_0 k := by decide +kernel
lemma power21_r2_1_eq : ∀ k : Fin 16, power21Expr 2 1 k = power21_r2_1 k := by decide +kernel
lemma power21_r2_2_eq : ∀ k : Fin 16, power21Expr 2 2 k = power21_r2_2 k := by decide +kernel
lemma power21_r2_3_eq : ∀ k : Fin 16, power21Expr 2 3 k = power21_r2_3 k := by decide +kernel
lemma power21_r2_4_eq : ∀ k : Fin 16, power21Expr 2 4 k = power21_r2_4 k := by decide +kernel
lemma power21_r2_5_eq : ∀ k : Fin 16, power21Expr 2 5 k = power21_r2_5 k := by decide +kernel
lemma power21_r2_6_eq : ∀ k : Fin 16, power21Expr 2 6 k = power21_r2_6 k := by decide +kernel
lemma power21_r2_7_eq : ∀ k : Fin 16, power21Expr 2 7 k = power21_r2_7 k := by decide +kernel
lemma power21_r2_8_eq : ∀ k : Fin 16, power21Expr 2 8 k = power21_r2_8 k := by decide +kernel
lemma power21_r2_9_eq : ∀ k : Fin 16, power21Expr 2 9 k = power21_r2_9 k := by decide +kernel
lemma power21_r2_10_eq : ∀ k : Fin 16, power21Expr 2 10 k = power21_r2_10 k := by decide +kernel
lemma power21_r2_11_eq : ∀ k : Fin 16, power21Expr 2 11 k = power21_r2_11 k := by decide +kernel
lemma power21_r2_12_eq : ∀ k : Fin 16, power21Expr 2 12 k = power21_r2_12 k := by decide +kernel
lemma power21_r2_13_eq : ∀ k : Fin 16, power21Expr 2 13 k = power21_r2_13 k := by decide +kernel
lemma power21_r2_14_eq : ∀ k : Fin 16, power21Expr 2 14 k = power21_r2_14 k := by decide +kernel
lemma power21_r2_15_eq : ∀ k : Fin 16, power21Expr 2 15 k = power21_r2_15 k := by decide +kernel
lemma power21_r2_eq (i k : Fin 16) : power21Expr 2 i k = power21_r2 i k := by
  fin_cases i
  · exact power21_r2_0_eq k
  · exact power21_r2_1_eq k
  · exact power21_r2_2_eq k
  · exact power21_r2_3_eq k
  · exact power21_r2_4_eq k
  · exact power21_r2_5_eq k
  · exact power21_r2_6_eq k
  · exact power21_r2_7_eq k
  · exact power21_r2_8_eq k
  · exact power21_r2_9_eq k
  · exact power21_r2_10_eq k
  · exact power21_r2_11_eq k
  · exact power21_r2_12_eq k
  · exact power21_r2_13_eq k
  · exact power21_r2_14_eq k
  · exact power21_r2_15_eq k
lemma power21_r3_0_eq : ∀ k : Fin 16, power21Expr 3 0 k = power21_r3_0 k := by decide +kernel
lemma power21_r3_1_eq : ∀ k : Fin 16, power21Expr 3 1 k = power21_r3_1 k := by decide +kernel
lemma power21_r3_2_eq : ∀ k : Fin 16, power21Expr 3 2 k = power21_r3_2 k := by decide +kernel
lemma power21_r3_3_eq : ∀ k : Fin 16, power21Expr 3 3 k = power21_r3_3 k := by decide +kernel
lemma power21_r3_4_eq : ∀ k : Fin 16, power21Expr 3 4 k = power21_r3_4 k := by decide +kernel
lemma power21_r3_5_eq : ∀ k : Fin 16, power21Expr 3 5 k = power21_r3_5 k := by decide +kernel
lemma power21_r3_6_eq : ∀ k : Fin 16, power21Expr 3 6 k = power21_r3_6 k := by decide +kernel
lemma power21_r3_7_eq : ∀ k : Fin 16, power21Expr 3 7 k = power21_r3_7 k := by decide +kernel
lemma power21_r3_8_eq : ∀ k : Fin 16, power21Expr 3 8 k = power21_r3_8 k := by decide +kernel
lemma power21_r3_9_eq : ∀ k : Fin 16, power21Expr 3 9 k = power21_r3_9 k := by decide +kernel
lemma power21_r3_10_eq : ∀ k : Fin 16, power21Expr 3 10 k = power21_r3_10 k := by decide +kernel
lemma power21_r3_11_eq : ∀ k : Fin 16, power21Expr 3 11 k = power21_r3_11 k := by decide +kernel
lemma power21_r3_12_eq : ∀ k : Fin 16, power21Expr 3 12 k = power21_r3_12 k := by decide +kernel
lemma power21_r3_13_eq : ∀ k : Fin 16, power21Expr 3 13 k = power21_r3_13 k := by decide +kernel
lemma power21_r3_14_eq : ∀ k : Fin 16, power21Expr 3 14 k = power21_r3_14 k := by decide +kernel
lemma power21_r3_15_eq : ∀ k : Fin 16, power21Expr 3 15 k = power21_r3_15 k := by decide +kernel
lemma power21_r3_eq (i k : Fin 16) : power21Expr 3 i k = power21_r3 i k := by
  fin_cases i
  · exact power21_r3_0_eq k
  · exact power21_r3_1_eq k
  · exact power21_r3_2_eq k
  · exact power21_r3_3_eq k
  · exact power21_r3_4_eq k
  · exact power21_r3_5_eq k
  · exact power21_r3_6_eq k
  · exact power21_r3_7_eq k
  · exact power21_r3_8_eq k
  · exact power21_r3_9_eq k
  · exact power21_r3_10_eq k
  · exact power21_r3_11_eq k
  · exact power21_r3_12_eq k
  · exact power21_r3_13_eq k
  · exact power21_r3_14_eq k
  · exact power21_r3_15_eq k
lemma power21_r4_0_eq : ∀ k : Fin 16, power21Expr 4 0 k = power21_r4_0 k := by decide +kernel
lemma power21_r4_1_eq : ∀ k : Fin 16, power21Expr 4 1 k = power21_r4_1 k := by decide +kernel
lemma power21_r4_2_eq : ∀ k : Fin 16, power21Expr 4 2 k = power21_r4_2 k := by decide +kernel
lemma power21_r4_3_eq : ∀ k : Fin 16, power21Expr 4 3 k = power21_r4_3 k := by decide +kernel
lemma power21_r4_4_eq : ∀ k : Fin 16, power21Expr 4 4 k = power21_r4_4 k := by decide +kernel
lemma power21_r4_5_eq : ∀ k : Fin 16, power21Expr 4 5 k = power21_r4_5 k := by decide +kernel
lemma power21_r4_6_eq : ∀ k : Fin 16, power21Expr 4 6 k = power21_r4_6 k := by decide +kernel
lemma power21_r4_7_eq : ∀ k : Fin 16, power21Expr 4 7 k = power21_r4_7 k := by decide +kernel
lemma power21_r4_8_eq : ∀ k : Fin 16, power21Expr 4 8 k = power21_r4_8 k := by decide +kernel
lemma power21_r4_9_eq : ∀ k : Fin 16, power21Expr 4 9 k = power21_r4_9 k := by decide +kernel
lemma power21_r4_10_eq : ∀ k : Fin 16, power21Expr 4 10 k = power21_r4_10 k := by decide +kernel
lemma power21_r4_11_eq : ∀ k : Fin 16, power21Expr 4 11 k = power21_r4_11 k := by decide +kernel
lemma power21_r4_12_eq : ∀ k : Fin 16, power21Expr 4 12 k = power21_r4_12 k := by decide +kernel
lemma power21_r4_13_eq : ∀ k : Fin 16, power21Expr 4 13 k = power21_r4_13 k := by decide +kernel
lemma power21_r4_14_eq : ∀ k : Fin 16, power21Expr 4 14 k = power21_r4_14 k := by decide +kernel
lemma power21_r4_15_eq : ∀ k : Fin 16, power21Expr 4 15 k = power21_r4_15 k := by decide +kernel
lemma power21_r4_eq (i k : Fin 16) : power21Expr 4 i k = power21_r4 i k := by
  fin_cases i
  · exact power21_r4_0_eq k
  · exact power21_r4_1_eq k
  · exact power21_r4_2_eq k
  · exact power21_r4_3_eq k
  · exact power21_r4_4_eq k
  · exact power21_r4_5_eq k
  · exact power21_r4_6_eq k
  · exact power21_r4_7_eq k
  · exact power21_r4_8_eq k
  · exact power21_r4_9_eq k
  · exact power21_r4_10_eq k
  · exact power21_r4_11_eq k
  · exact power21_r4_12_eq k
  · exact power21_r4_13_eq k
  · exact power21_r4_14_eq k
  · exact power21_r4_15_eq k
lemma power21_r5_0_eq : ∀ k : Fin 16, power21Expr 5 0 k = power21_r5_0 k := by decide +kernel
lemma power21_r5_1_eq : ∀ k : Fin 16, power21Expr 5 1 k = power21_r5_1 k := by decide +kernel
lemma power21_r5_2_eq : ∀ k : Fin 16, power21Expr 5 2 k = power21_r5_2 k := by decide +kernel
lemma power21_r5_3_eq : ∀ k : Fin 16, power21Expr 5 3 k = power21_r5_3 k := by decide +kernel
lemma power21_r5_4_eq : ∀ k : Fin 16, power21Expr 5 4 k = power21_r5_4 k := by decide +kernel
lemma power21_r5_5_eq : ∀ k : Fin 16, power21Expr 5 5 k = power21_r5_5 k := by decide +kernel
lemma power21_r5_6_eq : ∀ k : Fin 16, power21Expr 5 6 k = power21_r5_6 k := by decide +kernel
lemma power21_r5_7_eq : ∀ k : Fin 16, power21Expr 5 7 k = power21_r5_7 k := by decide +kernel
lemma power21_r5_8_eq : ∀ k : Fin 16, power21Expr 5 8 k = power21_r5_8 k := by decide +kernel
lemma power21_r5_9_eq : ∀ k : Fin 16, power21Expr 5 9 k = power21_r5_9 k := by decide +kernel
lemma power21_r5_10_eq : ∀ k : Fin 16, power21Expr 5 10 k = power21_r5_10 k := by decide +kernel
lemma power21_r5_11_eq : ∀ k : Fin 16, power21Expr 5 11 k = power21_r5_11 k := by decide +kernel
lemma power21_r5_12_eq : ∀ k : Fin 16, power21Expr 5 12 k = power21_r5_12 k := by decide +kernel
lemma power21_r5_13_eq : ∀ k : Fin 16, power21Expr 5 13 k = power21_r5_13 k := by decide +kernel
lemma power21_r5_14_eq : ∀ k : Fin 16, power21Expr 5 14 k = power21_r5_14 k := by decide +kernel
lemma power21_r5_15_eq : ∀ k : Fin 16, power21Expr 5 15 k = power21_r5_15 k := by decide +kernel
lemma power21_r5_eq (i k : Fin 16) : power21Expr 5 i k = power21_r5 i k := by
  fin_cases i
  · exact power21_r5_0_eq k
  · exact power21_r5_1_eq k
  · exact power21_r5_2_eq k
  · exact power21_r5_3_eq k
  · exact power21_r5_4_eq k
  · exact power21_r5_5_eq k
  · exact power21_r5_6_eq k
  · exact power21_r5_7_eq k
  · exact power21_r5_8_eq k
  · exact power21_r5_9_eq k
  · exact power21_r5_10_eq k
  · exact power21_r5_11_eq k
  · exact power21_r5_12_eq k
  · exact power21_r5_13_eq k
  · exact power21_r5_14_eq k
  · exact power21_r5_15_eq k
lemma power21_eq (j : Fin 6) (i k : Fin 16) : power21Expr j i k = power21 j i k := by
  fin_cases j
  · exact power21_r0_eq i k
  · exact power21_r1_eq i k
  · exact power21_r2_eq i k
  · exact power21_r3_eq i k
  · exact power21_r4_eq i k
  · exact power21_r5_eq i k
lemma power21_contains_e_oai (j : Fin 6) (i k : Fin 16) :
    (power21 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(21:ℕ))) := by
  rw [← power21_eq]
  unfold power21Expr
  convert exp_direct_step_e (power20_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.power21_contains_e_oai := @OAI.SharpPlanar.CachedData.power21_contains_e_oai
