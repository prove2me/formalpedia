-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.power13_contains_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T00:27:34.18713+00:00
-- url     : https://prove2.me/submissions/c8a9f7a9-cc99-47b6-ac7b-038033b25e01

import Mathlib
import Definitions.hex_c1.hex_d5.Def_OAIQ098E126
import Theorems.hex_20.hex_55.Thm_OAI_SharpPlanar_CachedData_power8_contains_e
import Theorems.hex_91.hex_27.Thm_OAI_SharpPlanar_IntegerBasis_exp_direct_step_e
import Theorems.hex_aa.hex_80.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Powers10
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
lemma power9_r0_0_eq : ∀ k : Fin 16, power9Expr 0 0 k = power9_r0_0 k := by decide +kernel
lemma power9_r0_1_eq : ∀ k : Fin 16, power9Expr 0 1 k = power9_r0_1 k := by decide +kernel
lemma power9_r0_2_eq : ∀ k : Fin 16, power9Expr 0 2 k = power9_r0_2 k := by decide +kernel
lemma power9_r0_3_eq : ∀ k : Fin 16, power9Expr 0 3 k = power9_r0_3 k := by decide +kernel
lemma power9_r0_4_eq : ∀ k : Fin 16, power9Expr 0 4 k = power9_r0_4 k := by decide +kernel
lemma power9_r0_5_eq : ∀ k : Fin 16, power9Expr 0 5 k = power9_r0_5 k := by decide +kernel
lemma power9_r0_6_eq : ∀ k : Fin 16, power9Expr 0 6 k = power9_r0_6 k := by decide +kernel
lemma power9_r0_7_eq : ∀ k : Fin 16, power9Expr 0 7 k = power9_r0_7 k := by decide +kernel
lemma power9_r0_8_eq : ∀ k : Fin 16, power9Expr 0 8 k = power9_r0_8 k := by decide +kernel
lemma power9_r0_9_eq : ∀ k : Fin 16, power9Expr 0 9 k = power9_r0_9 k := by decide +kernel
lemma power9_r0_10_eq : ∀ k : Fin 16, power9Expr 0 10 k = power9_r0_10 k := by decide +kernel
lemma power9_r0_11_eq : ∀ k : Fin 16, power9Expr 0 11 k = power9_r0_11 k := by decide +kernel
lemma power9_r0_12_eq : ∀ k : Fin 16, power9Expr 0 12 k = power9_r0_12 k := by decide +kernel
lemma power9_r0_13_eq : ∀ k : Fin 16, power9Expr 0 13 k = power9_r0_13 k := by decide +kernel
lemma power9_r0_14_eq : ∀ k : Fin 16, power9Expr 0 14 k = power9_r0_14 k := by decide +kernel
lemma power9_r0_15_eq : ∀ k : Fin 16, power9Expr 0 15 k = power9_r0_15 k := by decide +kernel
lemma power9_r0_eq (i k : Fin 16) : power9Expr 0 i k = power9_r0 i k := by
  fin_cases i
  · exact power9_r0_0_eq k
  · exact power9_r0_1_eq k
  · exact power9_r0_2_eq k
  · exact power9_r0_3_eq k
  · exact power9_r0_4_eq k
  · exact power9_r0_5_eq k
  · exact power9_r0_6_eq k
  · exact power9_r0_7_eq k
  · exact power9_r0_8_eq k
  · exact power9_r0_9_eq k
  · exact power9_r0_10_eq k
  · exact power9_r0_11_eq k
  · exact power9_r0_12_eq k
  · exact power9_r0_13_eq k
  · exact power9_r0_14_eq k
  · exact power9_r0_15_eq k
lemma power9_r1_0_eq : ∀ k : Fin 16, power9Expr 1 0 k = power9_r1_0 k := by decide +kernel
lemma power9_r1_1_eq : ∀ k : Fin 16, power9Expr 1 1 k = power9_r1_1 k := by decide +kernel
lemma power9_r1_2_eq : ∀ k : Fin 16, power9Expr 1 2 k = power9_r1_2 k := by decide +kernel
lemma power9_r1_3_eq : ∀ k : Fin 16, power9Expr 1 3 k = power9_r1_3 k := by decide +kernel
lemma power9_r1_4_eq : ∀ k : Fin 16, power9Expr 1 4 k = power9_r1_4 k := by decide +kernel
lemma power9_r1_5_eq : ∀ k : Fin 16, power9Expr 1 5 k = power9_r1_5 k := by decide +kernel
lemma power9_r1_6_eq : ∀ k : Fin 16, power9Expr 1 6 k = power9_r1_6 k := by decide +kernel
lemma power9_r1_7_eq : ∀ k : Fin 16, power9Expr 1 7 k = power9_r1_7 k := by decide +kernel
lemma power9_r1_8_eq : ∀ k : Fin 16, power9Expr 1 8 k = power9_r1_8 k := by decide +kernel
lemma power9_r1_9_eq : ∀ k : Fin 16, power9Expr 1 9 k = power9_r1_9 k := by decide +kernel
lemma power9_r1_10_eq : ∀ k : Fin 16, power9Expr 1 10 k = power9_r1_10 k := by decide +kernel
lemma power9_r1_11_eq : ∀ k : Fin 16, power9Expr 1 11 k = power9_r1_11 k := by decide +kernel
lemma power9_r1_12_eq : ∀ k : Fin 16, power9Expr 1 12 k = power9_r1_12 k := by decide +kernel
lemma power9_r1_13_eq : ∀ k : Fin 16, power9Expr 1 13 k = power9_r1_13 k := by decide +kernel
lemma power9_r1_14_eq : ∀ k : Fin 16, power9Expr 1 14 k = power9_r1_14 k := by decide +kernel
lemma power9_r1_15_eq : ∀ k : Fin 16, power9Expr 1 15 k = power9_r1_15 k := by decide +kernel
lemma power9_r1_eq (i k : Fin 16) : power9Expr 1 i k = power9_r1 i k := by
  fin_cases i
  · exact power9_r1_0_eq k
  · exact power9_r1_1_eq k
  · exact power9_r1_2_eq k
  · exact power9_r1_3_eq k
  · exact power9_r1_4_eq k
  · exact power9_r1_5_eq k
  · exact power9_r1_6_eq k
  · exact power9_r1_7_eq k
  · exact power9_r1_8_eq k
  · exact power9_r1_9_eq k
  · exact power9_r1_10_eq k
  · exact power9_r1_11_eq k
  · exact power9_r1_12_eq k
  · exact power9_r1_13_eq k
  · exact power9_r1_14_eq k
  · exact power9_r1_15_eq k
lemma power9_r2_0_eq : ∀ k : Fin 16, power9Expr 2 0 k = power9_r2_0 k := by decide +kernel
lemma power9_r2_1_eq : ∀ k : Fin 16, power9Expr 2 1 k = power9_r2_1 k := by decide +kernel
lemma power9_r2_2_eq : ∀ k : Fin 16, power9Expr 2 2 k = power9_r2_2 k := by decide +kernel
lemma power9_r2_3_eq : ∀ k : Fin 16, power9Expr 2 3 k = power9_r2_3 k := by decide +kernel
lemma power9_r2_4_eq : ∀ k : Fin 16, power9Expr 2 4 k = power9_r2_4 k := by decide +kernel
lemma power9_r2_5_eq : ∀ k : Fin 16, power9Expr 2 5 k = power9_r2_5 k := by decide +kernel
lemma power9_r2_6_eq : ∀ k : Fin 16, power9Expr 2 6 k = power9_r2_6 k := by decide +kernel
lemma power9_r2_7_eq : ∀ k : Fin 16, power9Expr 2 7 k = power9_r2_7 k := by decide +kernel
lemma power9_r2_8_eq : ∀ k : Fin 16, power9Expr 2 8 k = power9_r2_8 k := by decide +kernel
lemma power9_r2_9_eq : ∀ k : Fin 16, power9Expr 2 9 k = power9_r2_9 k := by decide +kernel
lemma power9_r2_10_eq : ∀ k : Fin 16, power9Expr 2 10 k = power9_r2_10 k := by decide +kernel
lemma power9_r2_11_eq : ∀ k : Fin 16, power9Expr 2 11 k = power9_r2_11 k := by decide +kernel
lemma power9_r2_12_eq : ∀ k : Fin 16, power9Expr 2 12 k = power9_r2_12 k := by decide +kernel
lemma power9_r2_13_eq : ∀ k : Fin 16, power9Expr 2 13 k = power9_r2_13 k := by decide +kernel
lemma power9_r2_14_eq : ∀ k : Fin 16, power9Expr 2 14 k = power9_r2_14 k := by decide +kernel
lemma power9_r2_15_eq : ∀ k : Fin 16, power9Expr 2 15 k = power9_r2_15 k := by decide +kernel
lemma power9_r2_eq (i k : Fin 16) : power9Expr 2 i k = power9_r2 i k := by
  fin_cases i
  · exact power9_r2_0_eq k
  · exact power9_r2_1_eq k
  · exact power9_r2_2_eq k
  · exact power9_r2_3_eq k
  · exact power9_r2_4_eq k
  · exact power9_r2_5_eq k
  · exact power9_r2_6_eq k
  · exact power9_r2_7_eq k
  · exact power9_r2_8_eq k
  · exact power9_r2_9_eq k
  · exact power9_r2_10_eq k
  · exact power9_r2_11_eq k
  · exact power9_r2_12_eq k
  · exact power9_r2_13_eq k
  · exact power9_r2_14_eq k
  · exact power9_r2_15_eq k
lemma power9_r3_0_eq : ∀ k : Fin 16, power9Expr 3 0 k = power9_r3_0 k := by decide +kernel
lemma power9_r3_1_eq : ∀ k : Fin 16, power9Expr 3 1 k = power9_r3_1 k := by decide +kernel
lemma power9_r3_2_eq : ∀ k : Fin 16, power9Expr 3 2 k = power9_r3_2 k := by decide +kernel
lemma power9_r3_3_eq : ∀ k : Fin 16, power9Expr 3 3 k = power9_r3_3 k := by decide +kernel
lemma power9_r3_4_eq : ∀ k : Fin 16, power9Expr 3 4 k = power9_r3_4 k := by decide +kernel
lemma power9_r3_5_eq : ∀ k : Fin 16, power9Expr 3 5 k = power9_r3_5 k := by decide +kernel
lemma power9_r3_6_eq : ∀ k : Fin 16, power9Expr 3 6 k = power9_r3_6 k := by decide +kernel
lemma power9_r3_7_eq : ∀ k : Fin 16, power9Expr 3 7 k = power9_r3_7 k := by decide +kernel
lemma power9_r3_8_eq : ∀ k : Fin 16, power9Expr 3 8 k = power9_r3_8 k := by decide +kernel
lemma power9_r3_9_eq : ∀ k : Fin 16, power9Expr 3 9 k = power9_r3_9 k := by decide +kernel
lemma power9_r3_10_eq : ∀ k : Fin 16, power9Expr 3 10 k = power9_r3_10 k := by decide +kernel
lemma power9_r3_11_eq : ∀ k : Fin 16, power9Expr 3 11 k = power9_r3_11 k := by decide +kernel
lemma power9_r3_12_eq : ∀ k : Fin 16, power9Expr 3 12 k = power9_r3_12 k := by decide +kernel
lemma power9_r3_13_eq : ∀ k : Fin 16, power9Expr 3 13 k = power9_r3_13 k := by decide +kernel
lemma power9_r3_14_eq : ∀ k : Fin 16, power9Expr 3 14 k = power9_r3_14 k := by decide +kernel
lemma power9_r3_15_eq : ∀ k : Fin 16, power9Expr 3 15 k = power9_r3_15 k := by decide +kernel
lemma power9_r3_eq (i k : Fin 16) : power9Expr 3 i k = power9_r3 i k := by
  fin_cases i
  · exact power9_r3_0_eq k
  · exact power9_r3_1_eq k
  · exact power9_r3_2_eq k
  · exact power9_r3_3_eq k
  · exact power9_r3_4_eq k
  · exact power9_r3_5_eq k
  · exact power9_r3_6_eq k
  · exact power9_r3_7_eq k
  · exact power9_r3_8_eq k
  · exact power9_r3_9_eq k
  · exact power9_r3_10_eq k
  · exact power9_r3_11_eq k
  · exact power9_r3_12_eq k
  · exact power9_r3_13_eq k
  · exact power9_r3_14_eq k
  · exact power9_r3_15_eq k
lemma power9_r4_0_eq : ∀ k : Fin 16, power9Expr 4 0 k = power9_r4_0 k := by decide +kernel
lemma power9_r4_1_eq : ∀ k : Fin 16, power9Expr 4 1 k = power9_r4_1 k := by decide +kernel
lemma power9_r4_2_eq : ∀ k : Fin 16, power9Expr 4 2 k = power9_r4_2 k := by decide +kernel
lemma power9_r4_3_eq : ∀ k : Fin 16, power9Expr 4 3 k = power9_r4_3 k := by decide +kernel
lemma power9_r4_4_eq : ∀ k : Fin 16, power9Expr 4 4 k = power9_r4_4 k := by decide +kernel
lemma power9_r4_5_eq : ∀ k : Fin 16, power9Expr 4 5 k = power9_r4_5 k := by decide +kernel
lemma power9_r4_6_eq : ∀ k : Fin 16, power9Expr 4 6 k = power9_r4_6 k := by decide +kernel
lemma power9_r4_7_eq : ∀ k : Fin 16, power9Expr 4 7 k = power9_r4_7 k := by decide +kernel
lemma power9_r4_8_eq : ∀ k : Fin 16, power9Expr 4 8 k = power9_r4_8 k := by decide +kernel
lemma power9_r4_9_eq : ∀ k : Fin 16, power9Expr 4 9 k = power9_r4_9 k := by decide +kernel
lemma power9_r4_10_eq : ∀ k : Fin 16, power9Expr 4 10 k = power9_r4_10 k := by decide +kernel
lemma power9_r4_11_eq : ∀ k : Fin 16, power9Expr 4 11 k = power9_r4_11 k := by decide +kernel
lemma power9_r4_12_eq : ∀ k : Fin 16, power9Expr 4 12 k = power9_r4_12 k := by decide +kernel
lemma power9_r4_13_eq : ∀ k : Fin 16, power9Expr 4 13 k = power9_r4_13 k := by decide +kernel
lemma power9_r4_14_eq : ∀ k : Fin 16, power9Expr 4 14 k = power9_r4_14 k := by decide +kernel
lemma power9_r4_15_eq : ∀ k : Fin 16, power9Expr 4 15 k = power9_r4_15 k := by decide +kernel
lemma power9_r4_eq (i k : Fin 16) : power9Expr 4 i k = power9_r4 i k := by
  fin_cases i
  · exact power9_r4_0_eq k
  · exact power9_r4_1_eq k
  · exact power9_r4_2_eq k
  · exact power9_r4_3_eq k
  · exact power9_r4_4_eq k
  · exact power9_r4_5_eq k
  · exact power9_r4_6_eq k
  · exact power9_r4_7_eq k
  · exact power9_r4_8_eq k
  · exact power9_r4_9_eq k
  · exact power9_r4_10_eq k
  · exact power9_r4_11_eq k
  · exact power9_r4_12_eq k
  · exact power9_r4_13_eq k
  · exact power9_r4_14_eq k
  · exact power9_r4_15_eq k
lemma power9_r5_0_eq : ∀ k : Fin 16, power9Expr 5 0 k = power9_r5_0 k := by decide +kernel
lemma power9_r5_1_eq : ∀ k : Fin 16, power9Expr 5 1 k = power9_r5_1 k := by decide +kernel
lemma power9_r5_2_eq : ∀ k : Fin 16, power9Expr 5 2 k = power9_r5_2 k := by decide +kernel
lemma power9_r5_3_eq : ∀ k : Fin 16, power9Expr 5 3 k = power9_r5_3 k := by decide +kernel
lemma power9_r5_4_eq : ∀ k : Fin 16, power9Expr 5 4 k = power9_r5_4 k := by decide +kernel
lemma power9_r5_5_eq : ∀ k : Fin 16, power9Expr 5 5 k = power9_r5_5 k := by decide +kernel
lemma power9_r5_6_eq : ∀ k : Fin 16, power9Expr 5 6 k = power9_r5_6 k := by decide +kernel
lemma power9_r5_7_eq : ∀ k : Fin 16, power9Expr 5 7 k = power9_r5_7 k := by decide +kernel
lemma power9_r5_8_eq : ∀ k : Fin 16, power9Expr 5 8 k = power9_r5_8 k := by decide +kernel
lemma power9_r5_9_eq : ∀ k : Fin 16, power9Expr 5 9 k = power9_r5_9 k := by decide +kernel
lemma power9_r5_10_eq : ∀ k : Fin 16, power9Expr 5 10 k = power9_r5_10 k := by decide +kernel
lemma power9_r5_11_eq : ∀ k : Fin 16, power9Expr 5 11 k = power9_r5_11 k := by decide +kernel
lemma power9_r5_12_eq : ∀ k : Fin 16, power9Expr 5 12 k = power9_r5_12 k := by decide +kernel
lemma power9_r5_13_eq : ∀ k : Fin 16, power9Expr 5 13 k = power9_r5_13 k := by decide +kernel
lemma power9_r5_14_eq : ∀ k : Fin 16, power9Expr 5 14 k = power9_r5_14 k := by decide +kernel
lemma power9_r5_15_eq : ∀ k : Fin 16, power9Expr 5 15 k = power9_r5_15 k := by decide +kernel
lemma power9_r5_eq (i k : Fin 16) : power9Expr 5 i k = power9_r5 i k := by
  fin_cases i
  · exact power9_r5_0_eq k
  · exact power9_r5_1_eq k
  · exact power9_r5_2_eq k
  · exact power9_r5_3_eq k
  · exact power9_r5_4_eq k
  · exact power9_r5_5_eq k
  · exact power9_r5_6_eq k
  · exact power9_r5_7_eq k
  · exact power9_r5_8_eq k
  · exact power9_r5_9_eq k
  · exact power9_r5_10_eq k
  · exact power9_r5_11_eq k
  · exact power9_r5_12_eq k
  · exact power9_r5_13_eq k
  · exact power9_r5_14_eq k
  · exact power9_r5_15_eq k
lemma power9_eq (j : Fin 6) (i k : Fin 16) : power9Expr j i k = power9 j i k := by
  fin_cases j
  · exact power9_r0_eq i k
  · exact power9_r1_eq i k
  · exact power9_r2_eq i k
  · exact power9_r3_eq i k
  · exact power9_r4_eq i k
  · exact power9_r5_eq i k
lemma power9_contains (j : Fin 6) (i k : Fin 16) :
    (power9 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(9:ℕ))) := by
  rw [← power9_eq]
  unfold power9Expr
  convert exp_direct_step_e (power8_contains_e j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power10_r0_0_eq : ∀ k : Fin 16, power10Expr 0 0 k = power10_r0_0 k := by decide +kernel
lemma power10_r0_1_eq : ∀ k : Fin 16, power10Expr 0 1 k = power10_r0_1 k := by decide +kernel
lemma power10_r0_2_eq : ∀ k : Fin 16, power10Expr 0 2 k = power10_r0_2 k := by decide +kernel
lemma power10_r0_3_eq : ∀ k : Fin 16, power10Expr 0 3 k = power10_r0_3 k := by decide +kernel
lemma power10_r0_4_eq : ∀ k : Fin 16, power10Expr 0 4 k = power10_r0_4 k := by decide +kernel
lemma power10_r0_5_eq : ∀ k : Fin 16, power10Expr 0 5 k = power10_r0_5 k := by decide +kernel
lemma power10_r0_6_eq : ∀ k : Fin 16, power10Expr 0 6 k = power10_r0_6 k := by decide +kernel
lemma power10_r0_7_eq : ∀ k : Fin 16, power10Expr 0 7 k = power10_r0_7 k := by decide +kernel
lemma power10_r0_8_eq : ∀ k : Fin 16, power10Expr 0 8 k = power10_r0_8 k := by decide +kernel
lemma power10_r0_9_eq : ∀ k : Fin 16, power10Expr 0 9 k = power10_r0_9 k := by decide +kernel
lemma power10_r0_10_eq : ∀ k : Fin 16, power10Expr 0 10 k = power10_r0_10 k := by decide +kernel
lemma power10_r0_11_eq : ∀ k : Fin 16, power10Expr 0 11 k = power10_r0_11 k := by decide +kernel
lemma power10_r0_12_eq : ∀ k : Fin 16, power10Expr 0 12 k = power10_r0_12 k := by decide +kernel
lemma power10_r0_13_eq : ∀ k : Fin 16, power10Expr 0 13 k = power10_r0_13 k := by decide +kernel
lemma power10_r0_14_eq : ∀ k : Fin 16, power10Expr 0 14 k = power10_r0_14 k := by decide +kernel
lemma power10_r0_15_eq : ∀ k : Fin 16, power10Expr 0 15 k = power10_r0_15 k := by decide +kernel
lemma power10_r0_eq (i k : Fin 16) : power10Expr 0 i k = power10_r0 i k := by
  fin_cases i
  · exact power10_r0_0_eq k
  · exact power10_r0_1_eq k
  · exact power10_r0_2_eq k
  · exact power10_r0_3_eq k
  · exact power10_r0_4_eq k
  · exact power10_r0_5_eq k
  · exact power10_r0_6_eq k
  · exact power10_r0_7_eq k
  · exact power10_r0_8_eq k
  · exact power10_r0_9_eq k
  · exact power10_r0_10_eq k
  · exact power10_r0_11_eq k
  · exact power10_r0_12_eq k
  · exact power10_r0_13_eq k
  · exact power10_r0_14_eq k
  · exact power10_r0_15_eq k
lemma power10_r1_0_eq : ∀ k : Fin 16, power10Expr 1 0 k = power10_r1_0 k := by decide +kernel
lemma power10_r1_1_eq : ∀ k : Fin 16, power10Expr 1 1 k = power10_r1_1 k := by decide +kernel
lemma power10_r1_2_eq : ∀ k : Fin 16, power10Expr 1 2 k = power10_r1_2 k := by decide +kernel
lemma power10_r1_3_eq : ∀ k : Fin 16, power10Expr 1 3 k = power10_r1_3 k := by decide +kernel
lemma power10_r1_4_eq : ∀ k : Fin 16, power10Expr 1 4 k = power10_r1_4 k := by decide +kernel
lemma power10_r1_5_eq : ∀ k : Fin 16, power10Expr 1 5 k = power10_r1_5 k := by decide +kernel
lemma power10_r1_6_eq : ∀ k : Fin 16, power10Expr 1 6 k = power10_r1_6 k := by decide +kernel
lemma power10_r1_7_eq : ∀ k : Fin 16, power10Expr 1 7 k = power10_r1_7 k := by decide +kernel
lemma power10_r1_8_eq : ∀ k : Fin 16, power10Expr 1 8 k = power10_r1_8 k := by decide +kernel
lemma power10_r1_9_eq : ∀ k : Fin 16, power10Expr 1 9 k = power10_r1_9 k := by decide +kernel
lemma power10_r1_10_eq : ∀ k : Fin 16, power10Expr 1 10 k = power10_r1_10 k := by decide +kernel
lemma power10_r1_11_eq : ∀ k : Fin 16, power10Expr 1 11 k = power10_r1_11 k := by decide +kernel
lemma power10_r1_12_eq : ∀ k : Fin 16, power10Expr 1 12 k = power10_r1_12 k := by decide +kernel
lemma power10_r1_13_eq : ∀ k : Fin 16, power10Expr 1 13 k = power10_r1_13 k := by decide +kernel
lemma power10_r1_14_eq : ∀ k : Fin 16, power10Expr 1 14 k = power10_r1_14 k := by decide +kernel
lemma power10_r1_15_eq : ∀ k : Fin 16, power10Expr 1 15 k = power10_r1_15 k := by decide +kernel
lemma power10_r1_eq (i k : Fin 16) : power10Expr 1 i k = power10_r1 i k := by
  fin_cases i
  · exact power10_r1_0_eq k
  · exact power10_r1_1_eq k
  · exact power10_r1_2_eq k
  · exact power10_r1_3_eq k
  · exact power10_r1_4_eq k
  · exact power10_r1_5_eq k
  · exact power10_r1_6_eq k
  · exact power10_r1_7_eq k
  · exact power10_r1_8_eq k
  · exact power10_r1_9_eq k
  · exact power10_r1_10_eq k
  · exact power10_r1_11_eq k
  · exact power10_r1_12_eq k
  · exact power10_r1_13_eq k
  · exact power10_r1_14_eq k
  · exact power10_r1_15_eq k
lemma power10_r2_0_eq : ∀ k : Fin 16, power10Expr 2 0 k = power10_r2_0 k := by decide +kernel
lemma power10_r2_1_eq : ∀ k : Fin 16, power10Expr 2 1 k = power10_r2_1 k := by decide +kernel
lemma power10_r2_2_eq : ∀ k : Fin 16, power10Expr 2 2 k = power10_r2_2 k := by decide +kernel
lemma power10_r2_3_eq : ∀ k : Fin 16, power10Expr 2 3 k = power10_r2_3 k := by decide +kernel
lemma power10_r2_4_eq : ∀ k : Fin 16, power10Expr 2 4 k = power10_r2_4 k := by decide +kernel
lemma power10_r2_5_eq : ∀ k : Fin 16, power10Expr 2 5 k = power10_r2_5 k := by decide +kernel
lemma power10_r2_6_eq : ∀ k : Fin 16, power10Expr 2 6 k = power10_r2_6 k := by decide +kernel
lemma power10_r2_7_eq : ∀ k : Fin 16, power10Expr 2 7 k = power10_r2_7 k := by decide +kernel
lemma power10_r2_8_eq : ∀ k : Fin 16, power10Expr 2 8 k = power10_r2_8 k := by decide +kernel
lemma power10_r2_9_eq : ∀ k : Fin 16, power10Expr 2 9 k = power10_r2_9 k := by decide +kernel
lemma power10_r2_10_eq : ∀ k : Fin 16, power10Expr 2 10 k = power10_r2_10 k := by decide +kernel
lemma power10_r2_11_eq : ∀ k : Fin 16, power10Expr 2 11 k = power10_r2_11 k := by decide +kernel
lemma power10_r2_12_eq : ∀ k : Fin 16, power10Expr 2 12 k = power10_r2_12 k := by decide +kernel
lemma power10_r2_13_eq : ∀ k : Fin 16, power10Expr 2 13 k = power10_r2_13 k := by decide +kernel
lemma power10_r2_14_eq : ∀ k : Fin 16, power10Expr 2 14 k = power10_r2_14 k := by decide +kernel
lemma power10_r2_15_eq : ∀ k : Fin 16, power10Expr 2 15 k = power10_r2_15 k := by decide +kernel
lemma power10_r2_eq (i k : Fin 16) : power10Expr 2 i k = power10_r2 i k := by
  fin_cases i
  · exact power10_r2_0_eq k
  · exact power10_r2_1_eq k
  · exact power10_r2_2_eq k
  · exact power10_r2_3_eq k
  · exact power10_r2_4_eq k
  · exact power10_r2_5_eq k
  · exact power10_r2_6_eq k
  · exact power10_r2_7_eq k
  · exact power10_r2_8_eq k
  · exact power10_r2_9_eq k
  · exact power10_r2_10_eq k
  · exact power10_r2_11_eq k
  · exact power10_r2_12_eq k
  · exact power10_r2_13_eq k
  · exact power10_r2_14_eq k
  · exact power10_r2_15_eq k
lemma power10_r3_0_eq : ∀ k : Fin 16, power10Expr 3 0 k = power10_r3_0 k := by decide +kernel
lemma power10_r3_1_eq : ∀ k : Fin 16, power10Expr 3 1 k = power10_r3_1 k := by decide +kernel
lemma power10_r3_2_eq : ∀ k : Fin 16, power10Expr 3 2 k = power10_r3_2 k := by decide +kernel
lemma power10_r3_3_eq : ∀ k : Fin 16, power10Expr 3 3 k = power10_r3_3 k := by decide +kernel
lemma power10_r3_4_eq : ∀ k : Fin 16, power10Expr 3 4 k = power10_r3_4 k := by decide +kernel
lemma power10_r3_5_eq : ∀ k : Fin 16, power10Expr 3 5 k = power10_r3_5 k := by decide +kernel
lemma power10_r3_6_eq : ∀ k : Fin 16, power10Expr 3 6 k = power10_r3_6 k := by decide +kernel
lemma power10_r3_7_eq : ∀ k : Fin 16, power10Expr 3 7 k = power10_r3_7 k := by decide +kernel
lemma power10_r3_8_eq : ∀ k : Fin 16, power10Expr 3 8 k = power10_r3_8 k := by decide +kernel
lemma power10_r3_9_eq : ∀ k : Fin 16, power10Expr 3 9 k = power10_r3_9 k := by decide +kernel
lemma power10_r3_10_eq : ∀ k : Fin 16, power10Expr 3 10 k = power10_r3_10 k := by decide +kernel
lemma power10_r3_11_eq : ∀ k : Fin 16, power10Expr 3 11 k = power10_r3_11 k := by decide +kernel
lemma power10_r3_12_eq : ∀ k : Fin 16, power10Expr 3 12 k = power10_r3_12 k := by decide +kernel
lemma power10_r3_13_eq : ∀ k : Fin 16, power10Expr 3 13 k = power10_r3_13 k := by decide +kernel
lemma power10_r3_14_eq : ∀ k : Fin 16, power10Expr 3 14 k = power10_r3_14 k := by decide +kernel
lemma power10_r3_15_eq : ∀ k : Fin 16, power10Expr 3 15 k = power10_r3_15 k := by decide +kernel
lemma power10_r3_eq (i k : Fin 16) : power10Expr 3 i k = power10_r3 i k := by
  fin_cases i
  · exact power10_r3_0_eq k
  · exact power10_r3_1_eq k
  · exact power10_r3_2_eq k
  · exact power10_r3_3_eq k
  · exact power10_r3_4_eq k
  · exact power10_r3_5_eq k
  · exact power10_r3_6_eq k
  · exact power10_r3_7_eq k
  · exact power10_r3_8_eq k
  · exact power10_r3_9_eq k
  · exact power10_r3_10_eq k
  · exact power10_r3_11_eq k
  · exact power10_r3_12_eq k
  · exact power10_r3_13_eq k
  · exact power10_r3_14_eq k
  · exact power10_r3_15_eq k
lemma power10_r4_0_eq : ∀ k : Fin 16, power10Expr 4 0 k = power10_r4_0 k := by decide +kernel
lemma power10_r4_1_eq : ∀ k : Fin 16, power10Expr 4 1 k = power10_r4_1 k := by decide +kernel
lemma power10_r4_2_eq : ∀ k : Fin 16, power10Expr 4 2 k = power10_r4_2 k := by decide +kernel
lemma power10_r4_3_eq : ∀ k : Fin 16, power10Expr 4 3 k = power10_r4_3 k := by decide +kernel
lemma power10_r4_4_eq : ∀ k : Fin 16, power10Expr 4 4 k = power10_r4_4 k := by decide +kernel
lemma power10_r4_5_eq : ∀ k : Fin 16, power10Expr 4 5 k = power10_r4_5 k := by decide +kernel
lemma power10_r4_6_eq : ∀ k : Fin 16, power10Expr 4 6 k = power10_r4_6 k := by decide +kernel
lemma power10_r4_7_eq : ∀ k : Fin 16, power10Expr 4 7 k = power10_r4_7 k := by decide +kernel
lemma power10_r4_8_eq : ∀ k : Fin 16, power10Expr 4 8 k = power10_r4_8 k := by decide +kernel
lemma power10_r4_9_eq : ∀ k : Fin 16, power10Expr 4 9 k = power10_r4_9 k := by decide +kernel
lemma power10_r4_10_eq : ∀ k : Fin 16, power10Expr 4 10 k = power10_r4_10 k := by decide +kernel
lemma power10_r4_11_eq : ∀ k : Fin 16, power10Expr 4 11 k = power10_r4_11 k := by decide +kernel
lemma power10_r4_12_eq : ∀ k : Fin 16, power10Expr 4 12 k = power10_r4_12 k := by decide +kernel
lemma power10_r4_13_eq : ∀ k : Fin 16, power10Expr 4 13 k = power10_r4_13 k := by decide +kernel
lemma power10_r4_14_eq : ∀ k : Fin 16, power10Expr 4 14 k = power10_r4_14 k := by decide +kernel
lemma power10_r4_15_eq : ∀ k : Fin 16, power10Expr 4 15 k = power10_r4_15 k := by decide +kernel
lemma power10_r4_eq (i k : Fin 16) : power10Expr 4 i k = power10_r4 i k := by
  fin_cases i
  · exact power10_r4_0_eq k
  · exact power10_r4_1_eq k
  · exact power10_r4_2_eq k
  · exact power10_r4_3_eq k
  · exact power10_r4_4_eq k
  · exact power10_r4_5_eq k
  · exact power10_r4_6_eq k
  · exact power10_r4_7_eq k
  · exact power10_r4_8_eq k
  · exact power10_r4_9_eq k
  · exact power10_r4_10_eq k
  · exact power10_r4_11_eq k
  · exact power10_r4_12_eq k
  · exact power10_r4_13_eq k
  · exact power10_r4_14_eq k
  · exact power10_r4_15_eq k
lemma power10_r5_0_eq : ∀ k : Fin 16, power10Expr 5 0 k = power10_r5_0 k := by decide +kernel
lemma power10_r5_1_eq : ∀ k : Fin 16, power10Expr 5 1 k = power10_r5_1 k := by decide +kernel
lemma power10_r5_2_eq : ∀ k : Fin 16, power10Expr 5 2 k = power10_r5_2 k := by decide +kernel
lemma power10_r5_3_eq : ∀ k : Fin 16, power10Expr 5 3 k = power10_r5_3 k := by decide +kernel
lemma power10_r5_4_eq : ∀ k : Fin 16, power10Expr 5 4 k = power10_r5_4 k := by decide +kernel
lemma power10_r5_5_eq : ∀ k : Fin 16, power10Expr 5 5 k = power10_r5_5 k := by decide +kernel
lemma power10_r5_6_eq : ∀ k : Fin 16, power10Expr 5 6 k = power10_r5_6 k := by decide +kernel
lemma power10_r5_7_eq : ∀ k : Fin 16, power10Expr 5 7 k = power10_r5_7 k := by decide +kernel
lemma power10_r5_8_eq : ∀ k : Fin 16, power10Expr 5 8 k = power10_r5_8 k := by decide +kernel
lemma power10_r5_9_eq : ∀ k : Fin 16, power10Expr 5 9 k = power10_r5_9 k := by decide +kernel
lemma power10_r5_10_eq : ∀ k : Fin 16, power10Expr 5 10 k = power10_r5_10 k := by decide +kernel
lemma power10_r5_11_eq : ∀ k : Fin 16, power10Expr 5 11 k = power10_r5_11 k := by decide +kernel
lemma power10_r5_12_eq : ∀ k : Fin 16, power10Expr 5 12 k = power10_r5_12 k := by decide +kernel
lemma power10_r5_13_eq : ∀ k : Fin 16, power10Expr 5 13 k = power10_r5_13 k := by decide +kernel
lemma power10_r5_14_eq : ∀ k : Fin 16, power10Expr 5 14 k = power10_r5_14 k := by decide +kernel
lemma power10_r5_15_eq : ∀ k : Fin 16, power10Expr 5 15 k = power10_r5_15 k := by decide +kernel
lemma power10_r5_eq (i k : Fin 16) : power10Expr 5 i k = power10_r5 i k := by
  fin_cases i
  · exact power10_r5_0_eq k
  · exact power10_r5_1_eq k
  · exact power10_r5_2_eq k
  · exact power10_r5_3_eq k
  · exact power10_r5_4_eq k
  · exact power10_r5_5_eq k
  · exact power10_r5_6_eq k
  · exact power10_r5_7_eq k
  · exact power10_r5_8_eq k
  · exact power10_r5_9_eq k
  · exact power10_r5_10_eq k
  · exact power10_r5_11_eq k
  · exact power10_r5_12_eq k
  · exact power10_r5_13_eq k
  · exact power10_r5_14_eq k
  · exact power10_r5_15_eq k
lemma power10_eq (j : Fin 6) (i k : Fin 16) : power10Expr j i k = power10 j i k := by
  fin_cases j
  · exact power10_r0_eq i k
  · exact power10_r1_eq i k
  · exact power10_r2_eq i k
  · exact power10_r3_eq i k
  · exact power10_r4_eq i k
  · exact power10_r5_eq i k
lemma power10_contains (j : Fin 6) (i k : Fin 16) :
    (power10 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(10:ℕ))) := by
  rw [← power10_eq]
  unfold power10Expr
  convert exp_direct_step_e (power9_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
end SharpPlanar.CachedData

end OAI
end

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
lemma power11_r0_0_eq : ∀ k : Fin 16, power11Expr 0 0 k = power11_r0_0 k := by decide +kernel
lemma power11_r0_1_eq : ∀ k : Fin 16, power11Expr 0 1 k = power11_r0_1 k := by decide +kernel
lemma power11_r0_2_eq : ∀ k : Fin 16, power11Expr 0 2 k = power11_r0_2 k := by decide +kernel
lemma power11_r0_3_eq : ∀ k : Fin 16, power11Expr 0 3 k = power11_r0_3 k := by decide +kernel
lemma power11_r0_4_eq : ∀ k : Fin 16, power11Expr 0 4 k = power11_r0_4 k := by decide +kernel
lemma power11_r0_5_eq : ∀ k : Fin 16, power11Expr 0 5 k = power11_r0_5 k := by decide +kernel
lemma power11_r0_6_eq : ∀ k : Fin 16, power11Expr 0 6 k = power11_r0_6 k := by decide +kernel
lemma power11_r0_7_eq : ∀ k : Fin 16, power11Expr 0 7 k = power11_r0_7 k := by decide +kernel
lemma power11_r0_8_eq : ∀ k : Fin 16, power11Expr 0 8 k = power11_r0_8 k := by decide +kernel
lemma power11_r0_9_eq : ∀ k : Fin 16, power11Expr 0 9 k = power11_r0_9 k := by decide +kernel
lemma power11_r0_10_eq : ∀ k : Fin 16, power11Expr 0 10 k = power11_r0_10 k := by decide +kernel
lemma power11_r0_11_eq : ∀ k : Fin 16, power11Expr 0 11 k = power11_r0_11 k := by decide +kernel
lemma power11_r0_12_eq : ∀ k : Fin 16, power11Expr 0 12 k = power11_r0_12 k := by decide +kernel
lemma power11_r0_13_eq : ∀ k : Fin 16, power11Expr 0 13 k = power11_r0_13 k := by decide +kernel
lemma power11_r0_14_eq : ∀ k : Fin 16, power11Expr 0 14 k = power11_r0_14 k := by decide +kernel
lemma power11_r0_15_eq : ∀ k : Fin 16, power11Expr 0 15 k = power11_r0_15 k := by decide +kernel
lemma power11_r0_eq (i k : Fin 16) : power11Expr 0 i k = power11_r0 i k := by
  fin_cases i
  · exact power11_r0_0_eq k
  · exact power11_r0_1_eq k
  · exact power11_r0_2_eq k
  · exact power11_r0_3_eq k
  · exact power11_r0_4_eq k
  · exact power11_r0_5_eq k
  · exact power11_r0_6_eq k
  · exact power11_r0_7_eq k
  · exact power11_r0_8_eq k
  · exact power11_r0_9_eq k
  · exact power11_r0_10_eq k
  · exact power11_r0_11_eq k
  · exact power11_r0_12_eq k
  · exact power11_r0_13_eq k
  · exact power11_r0_14_eq k
  · exact power11_r0_15_eq k
lemma power11_r1_0_eq : ∀ k : Fin 16, power11Expr 1 0 k = power11_r1_0 k := by decide +kernel
lemma power11_r1_1_eq : ∀ k : Fin 16, power11Expr 1 1 k = power11_r1_1 k := by decide +kernel
lemma power11_r1_2_eq : ∀ k : Fin 16, power11Expr 1 2 k = power11_r1_2 k := by decide +kernel
lemma power11_r1_3_eq : ∀ k : Fin 16, power11Expr 1 3 k = power11_r1_3 k := by decide +kernel
lemma power11_r1_4_eq : ∀ k : Fin 16, power11Expr 1 4 k = power11_r1_4 k := by decide +kernel
lemma power11_r1_5_eq : ∀ k : Fin 16, power11Expr 1 5 k = power11_r1_5 k := by decide +kernel
lemma power11_r1_6_eq : ∀ k : Fin 16, power11Expr 1 6 k = power11_r1_6 k := by decide +kernel
lemma power11_r1_7_eq : ∀ k : Fin 16, power11Expr 1 7 k = power11_r1_7 k := by decide +kernel
lemma power11_r1_8_eq : ∀ k : Fin 16, power11Expr 1 8 k = power11_r1_8 k := by decide +kernel
lemma power11_r1_9_eq : ∀ k : Fin 16, power11Expr 1 9 k = power11_r1_9 k := by decide +kernel
lemma power11_r1_10_eq : ∀ k : Fin 16, power11Expr 1 10 k = power11_r1_10 k := by decide +kernel
lemma power11_r1_11_eq : ∀ k : Fin 16, power11Expr 1 11 k = power11_r1_11 k := by decide +kernel
lemma power11_r1_12_eq : ∀ k : Fin 16, power11Expr 1 12 k = power11_r1_12 k := by decide +kernel
lemma power11_r1_13_eq : ∀ k : Fin 16, power11Expr 1 13 k = power11_r1_13 k := by decide +kernel
lemma power11_r1_14_eq : ∀ k : Fin 16, power11Expr 1 14 k = power11_r1_14 k := by decide +kernel
lemma power11_r1_15_eq : ∀ k : Fin 16, power11Expr 1 15 k = power11_r1_15 k := by decide +kernel
lemma power11_r1_eq (i k : Fin 16) : power11Expr 1 i k = power11_r1 i k := by
  fin_cases i
  · exact power11_r1_0_eq k
  · exact power11_r1_1_eq k
  · exact power11_r1_2_eq k
  · exact power11_r1_3_eq k
  · exact power11_r1_4_eq k
  · exact power11_r1_5_eq k
  · exact power11_r1_6_eq k
  · exact power11_r1_7_eq k
  · exact power11_r1_8_eq k
  · exact power11_r1_9_eq k
  · exact power11_r1_10_eq k
  · exact power11_r1_11_eq k
  · exact power11_r1_12_eq k
  · exact power11_r1_13_eq k
  · exact power11_r1_14_eq k
  · exact power11_r1_15_eq k
lemma power11_r2_0_eq : ∀ k : Fin 16, power11Expr 2 0 k = power11_r2_0 k := by decide +kernel
lemma power11_r2_1_eq : ∀ k : Fin 16, power11Expr 2 1 k = power11_r2_1 k := by decide +kernel
lemma power11_r2_2_eq : ∀ k : Fin 16, power11Expr 2 2 k = power11_r2_2 k := by decide +kernel
lemma power11_r2_3_eq : ∀ k : Fin 16, power11Expr 2 3 k = power11_r2_3 k := by decide +kernel
lemma power11_r2_4_eq : ∀ k : Fin 16, power11Expr 2 4 k = power11_r2_4 k := by decide +kernel
lemma power11_r2_5_eq : ∀ k : Fin 16, power11Expr 2 5 k = power11_r2_5 k := by decide +kernel
lemma power11_r2_6_eq : ∀ k : Fin 16, power11Expr 2 6 k = power11_r2_6 k := by decide +kernel
lemma power11_r2_7_eq : ∀ k : Fin 16, power11Expr 2 7 k = power11_r2_7 k := by decide +kernel
lemma power11_r2_8_eq : ∀ k : Fin 16, power11Expr 2 8 k = power11_r2_8 k := by decide +kernel
lemma power11_r2_9_eq : ∀ k : Fin 16, power11Expr 2 9 k = power11_r2_9 k := by decide +kernel
lemma power11_r2_10_eq : ∀ k : Fin 16, power11Expr 2 10 k = power11_r2_10 k := by decide +kernel
lemma power11_r2_11_eq : ∀ k : Fin 16, power11Expr 2 11 k = power11_r2_11 k := by decide +kernel
lemma power11_r2_12_eq : ∀ k : Fin 16, power11Expr 2 12 k = power11_r2_12 k := by decide +kernel
lemma power11_r2_13_eq : ∀ k : Fin 16, power11Expr 2 13 k = power11_r2_13 k := by decide +kernel
lemma power11_r2_14_eq : ∀ k : Fin 16, power11Expr 2 14 k = power11_r2_14 k := by decide +kernel
lemma power11_r2_15_eq : ∀ k : Fin 16, power11Expr 2 15 k = power11_r2_15 k := by decide +kernel
lemma power11_r2_eq (i k : Fin 16) : power11Expr 2 i k = power11_r2 i k := by
  fin_cases i
  · exact power11_r2_0_eq k
  · exact power11_r2_1_eq k
  · exact power11_r2_2_eq k
  · exact power11_r2_3_eq k
  · exact power11_r2_4_eq k
  · exact power11_r2_5_eq k
  · exact power11_r2_6_eq k
  · exact power11_r2_7_eq k
  · exact power11_r2_8_eq k
  · exact power11_r2_9_eq k
  · exact power11_r2_10_eq k
  · exact power11_r2_11_eq k
  · exact power11_r2_12_eq k
  · exact power11_r2_13_eq k
  · exact power11_r2_14_eq k
  · exact power11_r2_15_eq k
lemma power11_r3_0_eq : ∀ k : Fin 16, power11Expr 3 0 k = power11_r3_0 k := by decide +kernel
lemma power11_r3_1_eq : ∀ k : Fin 16, power11Expr 3 1 k = power11_r3_1 k := by decide +kernel
lemma power11_r3_2_eq : ∀ k : Fin 16, power11Expr 3 2 k = power11_r3_2 k := by decide +kernel
lemma power11_r3_3_eq : ∀ k : Fin 16, power11Expr 3 3 k = power11_r3_3 k := by decide +kernel
lemma power11_r3_4_eq : ∀ k : Fin 16, power11Expr 3 4 k = power11_r3_4 k := by decide +kernel
lemma power11_r3_5_eq : ∀ k : Fin 16, power11Expr 3 5 k = power11_r3_5 k := by decide +kernel
lemma power11_r3_6_eq : ∀ k : Fin 16, power11Expr 3 6 k = power11_r3_6 k := by decide +kernel
lemma power11_r3_7_eq : ∀ k : Fin 16, power11Expr 3 7 k = power11_r3_7 k := by decide +kernel
lemma power11_r3_8_eq : ∀ k : Fin 16, power11Expr 3 8 k = power11_r3_8 k := by decide +kernel
lemma power11_r3_9_eq : ∀ k : Fin 16, power11Expr 3 9 k = power11_r3_9 k := by decide +kernel
lemma power11_r3_10_eq : ∀ k : Fin 16, power11Expr 3 10 k = power11_r3_10 k := by decide +kernel
lemma power11_r3_11_eq : ∀ k : Fin 16, power11Expr 3 11 k = power11_r3_11 k := by decide +kernel
lemma power11_r3_12_eq : ∀ k : Fin 16, power11Expr 3 12 k = power11_r3_12 k := by decide +kernel
lemma power11_r3_13_eq : ∀ k : Fin 16, power11Expr 3 13 k = power11_r3_13 k := by decide +kernel
lemma power11_r3_14_eq : ∀ k : Fin 16, power11Expr 3 14 k = power11_r3_14 k := by decide +kernel
lemma power11_r3_15_eq : ∀ k : Fin 16, power11Expr 3 15 k = power11_r3_15 k := by decide +kernel
lemma power11_r3_eq (i k : Fin 16) : power11Expr 3 i k = power11_r3 i k := by
  fin_cases i
  · exact power11_r3_0_eq k
  · exact power11_r3_1_eq k
  · exact power11_r3_2_eq k
  · exact power11_r3_3_eq k
  · exact power11_r3_4_eq k
  · exact power11_r3_5_eq k
  · exact power11_r3_6_eq k
  · exact power11_r3_7_eq k
  · exact power11_r3_8_eq k
  · exact power11_r3_9_eq k
  · exact power11_r3_10_eq k
  · exact power11_r3_11_eq k
  · exact power11_r3_12_eq k
  · exact power11_r3_13_eq k
  · exact power11_r3_14_eq k
  · exact power11_r3_15_eq k
lemma power11_r4_0_eq : ∀ k : Fin 16, power11Expr 4 0 k = power11_r4_0 k := by decide +kernel
lemma power11_r4_1_eq : ∀ k : Fin 16, power11Expr 4 1 k = power11_r4_1 k := by decide +kernel
lemma power11_r4_2_eq : ∀ k : Fin 16, power11Expr 4 2 k = power11_r4_2 k := by decide +kernel
lemma power11_r4_3_eq : ∀ k : Fin 16, power11Expr 4 3 k = power11_r4_3 k := by decide +kernel
lemma power11_r4_4_eq : ∀ k : Fin 16, power11Expr 4 4 k = power11_r4_4 k := by decide +kernel
lemma power11_r4_5_eq : ∀ k : Fin 16, power11Expr 4 5 k = power11_r4_5 k := by decide +kernel
lemma power11_r4_6_eq : ∀ k : Fin 16, power11Expr 4 6 k = power11_r4_6 k := by decide +kernel
lemma power11_r4_7_eq : ∀ k : Fin 16, power11Expr 4 7 k = power11_r4_7 k := by decide +kernel
lemma power11_r4_8_eq : ∀ k : Fin 16, power11Expr 4 8 k = power11_r4_8 k := by decide +kernel
lemma power11_r4_9_eq : ∀ k : Fin 16, power11Expr 4 9 k = power11_r4_9 k := by decide +kernel
lemma power11_r4_10_eq : ∀ k : Fin 16, power11Expr 4 10 k = power11_r4_10 k := by decide +kernel
lemma power11_r4_11_eq : ∀ k : Fin 16, power11Expr 4 11 k = power11_r4_11 k := by decide +kernel
lemma power11_r4_12_eq : ∀ k : Fin 16, power11Expr 4 12 k = power11_r4_12 k := by decide +kernel
lemma power11_r4_13_eq : ∀ k : Fin 16, power11Expr 4 13 k = power11_r4_13 k := by decide +kernel
lemma power11_r4_14_eq : ∀ k : Fin 16, power11Expr 4 14 k = power11_r4_14 k := by decide +kernel
lemma power11_r4_15_eq : ∀ k : Fin 16, power11Expr 4 15 k = power11_r4_15 k := by decide +kernel
lemma power11_r4_eq (i k : Fin 16) : power11Expr 4 i k = power11_r4 i k := by
  fin_cases i
  · exact power11_r4_0_eq k
  · exact power11_r4_1_eq k
  · exact power11_r4_2_eq k
  · exact power11_r4_3_eq k
  · exact power11_r4_4_eq k
  · exact power11_r4_5_eq k
  · exact power11_r4_6_eq k
  · exact power11_r4_7_eq k
  · exact power11_r4_8_eq k
  · exact power11_r4_9_eq k
  · exact power11_r4_10_eq k
  · exact power11_r4_11_eq k
  · exact power11_r4_12_eq k
  · exact power11_r4_13_eq k
  · exact power11_r4_14_eq k
  · exact power11_r4_15_eq k
lemma power11_r5_0_eq : ∀ k : Fin 16, power11Expr 5 0 k = power11_r5_0 k := by decide +kernel
lemma power11_r5_1_eq : ∀ k : Fin 16, power11Expr 5 1 k = power11_r5_1 k := by decide +kernel
lemma power11_r5_2_eq : ∀ k : Fin 16, power11Expr 5 2 k = power11_r5_2 k := by decide +kernel
lemma power11_r5_3_eq : ∀ k : Fin 16, power11Expr 5 3 k = power11_r5_3 k := by decide +kernel
lemma power11_r5_4_eq : ∀ k : Fin 16, power11Expr 5 4 k = power11_r5_4 k := by decide +kernel
lemma power11_r5_5_eq : ∀ k : Fin 16, power11Expr 5 5 k = power11_r5_5 k := by decide +kernel
lemma power11_r5_6_eq : ∀ k : Fin 16, power11Expr 5 6 k = power11_r5_6 k := by decide +kernel
lemma power11_r5_7_eq : ∀ k : Fin 16, power11Expr 5 7 k = power11_r5_7 k := by decide +kernel
lemma power11_r5_8_eq : ∀ k : Fin 16, power11Expr 5 8 k = power11_r5_8 k := by decide +kernel
lemma power11_r5_9_eq : ∀ k : Fin 16, power11Expr 5 9 k = power11_r5_9 k := by decide +kernel
lemma power11_r5_10_eq : ∀ k : Fin 16, power11Expr 5 10 k = power11_r5_10 k := by decide +kernel
lemma power11_r5_11_eq : ∀ k : Fin 16, power11Expr 5 11 k = power11_r5_11 k := by decide +kernel
lemma power11_r5_12_eq : ∀ k : Fin 16, power11Expr 5 12 k = power11_r5_12 k := by decide +kernel
lemma power11_r5_13_eq : ∀ k : Fin 16, power11Expr 5 13 k = power11_r5_13 k := by decide +kernel
lemma power11_r5_14_eq : ∀ k : Fin 16, power11Expr 5 14 k = power11_r5_14 k := by decide +kernel
lemma power11_r5_15_eq : ∀ k : Fin 16, power11Expr 5 15 k = power11_r5_15 k := by decide +kernel
lemma power11_r5_eq (i k : Fin 16) : power11Expr 5 i k = power11_r5 i k := by
  fin_cases i
  · exact power11_r5_0_eq k
  · exact power11_r5_1_eq k
  · exact power11_r5_2_eq k
  · exact power11_r5_3_eq k
  · exact power11_r5_4_eq k
  · exact power11_r5_5_eq k
  · exact power11_r5_6_eq k
  · exact power11_r5_7_eq k
  · exact power11_r5_8_eq k
  · exact power11_r5_9_eq k
  · exact power11_r5_10_eq k
  · exact power11_r5_11_eq k
  · exact power11_r5_12_eq k
  · exact power11_r5_13_eq k
  · exact power11_r5_14_eq k
  · exact power11_r5_15_eq k
lemma power11_eq (j : Fin 6) (i k : Fin 16) : power11Expr j i k = power11 j i k := by
  fin_cases j
  · exact power11_r0_eq i k
  · exact power11_r1_eq i k
  · exact power11_r2_eq i k
  · exact power11_r3_eq i k
  · exact power11_r4_eq i k
  · exact power11_r5_eq i k
lemma power11_contains (j : Fin 6) (i k : Fin 16) :
    (power11 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(11:ℕ))) := by
  rw [← power11_eq]
  unfold power11Expr
  convert exp_direct_step_e (power10_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power12_r0_0_eq : ∀ k : Fin 16, power12Expr 0 0 k = power12_r0_0 k := by decide +kernel
lemma power12_r0_1_eq : ∀ k : Fin 16, power12Expr 0 1 k = power12_r0_1 k := by decide +kernel
lemma power12_r0_2_eq : ∀ k : Fin 16, power12Expr 0 2 k = power12_r0_2 k := by decide +kernel
lemma power12_r0_3_eq : ∀ k : Fin 16, power12Expr 0 3 k = power12_r0_3 k := by decide +kernel
lemma power12_r0_4_eq : ∀ k : Fin 16, power12Expr 0 4 k = power12_r0_4 k := by decide +kernel
lemma power12_r0_5_eq : ∀ k : Fin 16, power12Expr 0 5 k = power12_r0_5 k := by decide +kernel
lemma power12_r0_6_eq : ∀ k : Fin 16, power12Expr 0 6 k = power12_r0_6 k := by decide +kernel
lemma power12_r0_7_eq : ∀ k : Fin 16, power12Expr 0 7 k = power12_r0_7 k := by decide +kernel
lemma power12_r0_8_eq : ∀ k : Fin 16, power12Expr 0 8 k = power12_r0_8 k := by decide +kernel
lemma power12_r0_9_eq : ∀ k : Fin 16, power12Expr 0 9 k = power12_r0_9 k := by decide +kernel
lemma power12_r0_10_eq : ∀ k : Fin 16, power12Expr 0 10 k = power12_r0_10 k := by decide +kernel
lemma power12_r0_11_eq : ∀ k : Fin 16, power12Expr 0 11 k = power12_r0_11 k := by decide +kernel
lemma power12_r0_12_eq : ∀ k : Fin 16, power12Expr 0 12 k = power12_r0_12 k := by decide +kernel
lemma power12_r0_13_eq : ∀ k : Fin 16, power12Expr 0 13 k = power12_r0_13 k := by decide +kernel
lemma power12_r0_14_eq : ∀ k : Fin 16, power12Expr 0 14 k = power12_r0_14 k := by decide +kernel
lemma power12_r0_15_eq : ∀ k : Fin 16, power12Expr 0 15 k = power12_r0_15 k := by decide +kernel
lemma power12_r0_eq (i k : Fin 16) : power12Expr 0 i k = power12_r0 i k := by
  fin_cases i
  · exact power12_r0_0_eq k
  · exact power12_r0_1_eq k
  · exact power12_r0_2_eq k
  · exact power12_r0_3_eq k
  · exact power12_r0_4_eq k
  · exact power12_r0_5_eq k
  · exact power12_r0_6_eq k
  · exact power12_r0_7_eq k
  · exact power12_r0_8_eq k
  · exact power12_r0_9_eq k
  · exact power12_r0_10_eq k
  · exact power12_r0_11_eq k
  · exact power12_r0_12_eq k
  · exact power12_r0_13_eq k
  · exact power12_r0_14_eq k
  · exact power12_r0_15_eq k
lemma power12_r1_0_eq : ∀ k : Fin 16, power12Expr 1 0 k = power12_r1_0 k := by decide +kernel
lemma power12_r1_1_eq : ∀ k : Fin 16, power12Expr 1 1 k = power12_r1_1 k := by decide +kernel
lemma power12_r1_2_eq : ∀ k : Fin 16, power12Expr 1 2 k = power12_r1_2 k := by decide +kernel
lemma power12_r1_3_eq : ∀ k : Fin 16, power12Expr 1 3 k = power12_r1_3 k := by decide +kernel
lemma power12_r1_4_eq : ∀ k : Fin 16, power12Expr 1 4 k = power12_r1_4 k := by decide +kernel
lemma power12_r1_5_eq : ∀ k : Fin 16, power12Expr 1 5 k = power12_r1_5 k := by decide +kernel
lemma power12_r1_6_eq : ∀ k : Fin 16, power12Expr 1 6 k = power12_r1_6 k := by decide +kernel
lemma power12_r1_7_eq : ∀ k : Fin 16, power12Expr 1 7 k = power12_r1_7 k := by decide +kernel
lemma power12_r1_8_eq : ∀ k : Fin 16, power12Expr 1 8 k = power12_r1_8 k := by decide +kernel
lemma power12_r1_9_eq : ∀ k : Fin 16, power12Expr 1 9 k = power12_r1_9 k := by decide +kernel
lemma power12_r1_10_eq : ∀ k : Fin 16, power12Expr 1 10 k = power12_r1_10 k := by decide +kernel
lemma power12_r1_11_eq : ∀ k : Fin 16, power12Expr 1 11 k = power12_r1_11 k := by decide +kernel
lemma power12_r1_12_eq : ∀ k : Fin 16, power12Expr 1 12 k = power12_r1_12 k := by decide +kernel
lemma power12_r1_13_eq : ∀ k : Fin 16, power12Expr 1 13 k = power12_r1_13 k := by decide +kernel
lemma power12_r1_14_eq : ∀ k : Fin 16, power12Expr 1 14 k = power12_r1_14 k := by decide +kernel
lemma power12_r1_15_eq : ∀ k : Fin 16, power12Expr 1 15 k = power12_r1_15 k := by decide +kernel
lemma power12_r1_eq (i k : Fin 16) : power12Expr 1 i k = power12_r1 i k := by
  fin_cases i
  · exact power12_r1_0_eq k
  · exact power12_r1_1_eq k
  · exact power12_r1_2_eq k
  · exact power12_r1_3_eq k
  · exact power12_r1_4_eq k
  · exact power12_r1_5_eq k
  · exact power12_r1_6_eq k
  · exact power12_r1_7_eq k
  · exact power12_r1_8_eq k
  · exact power12_r1_9_eq k
  · exact power12_r1_10_eq k
  · exact power12_r1_11_eq k
  · exact power12_r1_12_eq k
  · exact power12_r1_13_eq k
  · exact power12_r1_14_eq k
  · exact power12_r1_15_eq k
lemma power12_r2_0_eq : ∀ k : Fin 16, power12Expr 2 0 k = power12_r2_0 k := by decide +kernel
lemma power12_r2_1_eq : ∀ k : Fin 16, power12Expr 2 1 k = power12_r2_1 k := by decide +kernel
lemma power12_r2_2_eq : ∀ k : Fin 16, power12Expr 2 2 k = power12_r2_2 k := by decide +kernel
lemma power12_r2_3_eq : ∀ k : Fin 16, power12Expr 2 3 k = power12_r2_3 k := by decide +kernel
lemma power12_r2_4_eq : ∀ k : Fin 16, power12Expr 2 4 k = power12_r2_4 k := by decide +kernel
lemma power12_r2_5_eq : ∀ k : Fin 16, power12Expr 2 5 k = power12_r2_5 k := by decide +kernel
lemma power12_r2_6_eq : ∀ k : Fin 16, power12Expr 2 6 k = power12_r2_6 k := by decide +kernel
lemma power12_r2_7_eq : ∀ k : Fin 16, power12Expr 2 7 k = power12_r2_7 k := by decide +kernel
lemma power12_r2_8_eq : ∀ k : Fin 16, power12Expr 2 8 k = power12_r2_8 k := by decide +kernel
lemma power12_r2_9_eq : ∀ k : Fin 16, power12Expr 2 9 k = power12_r2_9 k := by decide +kernel
lemma power12_r2_10_eq : ∀ k : Fin 16, power12Expr 2 10 k = power12_r2_10 k := by decide +kernel
lemma power12_r2_11_eq : ∀ k : Fin 16, power12Expr 2 11 k = power12_r2_11 k := by decide +kernel
lemma power12_r2_12_eq : ∀ k : Fin 16, power12Expr 2 12 k = power12_r2_12 k := by decide +kernel
lemma power12_r2_13_eq : ∀ k : Fin 16, power12Expr 2 13 k = power12_r2_13 k := by decide +kernel
lemma power12_r2_14_eq : ∀ k : Fin 16, power12Expr 2 14 k = power12_r2_14 k := by decide +kernel
lemma power12_r2_15_eq : ∀ k : Fin 16, power12Expr 2 15 k = power12_r2_15 k := by decide +kernel
lemma power12_r2_eq (i k : Fin 16) : power12Expr 2 i k = power12_r2 i k := by
  fin_cases i
  · exact power12_r2_0_eq k
  · exact power12_r2_1_eq k
  · exact power12_r2_2_eq k
  · exact power12_r2_3_eq k
  · exact power12_r2_4_eq k
  · exact power12_r2_5_eq k
  · exact power12_r2_6_eq k
  · exact power12_r2_7_eq k
  · exact power12_r2_8_eq k
  · exact power12_r2_9_eq k
  · exact power12_r2_10_eq k
  · exact power12_r2_11_eq k
  · exact power12_r2_12_eq k
  · exact power12_r2_13_eq k
  · exact power12_r2_14_eq k
  · exact power12_r2_15_eq k
lemma power12_r3_0_eq : ∀ k : Fin 16, power12Expr 3 0 k = power12_r3_0 k := by decide +kernel
lemma power12_r3_1_eq : ∀ k : Fin 16, power12Expr 3 1 k = power12_r3_1 k := by decide +kernel
lemma power12_r3_2_eq : ∀ k : Fin 16, power12Expr 3 2 k = power12_r3_2 k := by decide +kernel
lemma power12_r3_3_eq : ∀ k : Fin 16, power12Expr 3 3 k = power12_r3_3 k := by decide +kernel
lemma power12_r3_4_eq : ∀ k : Fin 16, power12Expr 3 4 k = power12_r3_4 k := by decide +kernel
lemma power12_r3_5_eq : ∀ k : Fin 16, power12Expr 3 5 k = power12_r3_5 k := by decide +kernel
lemma power12_r3_6_eq : ∀ k : Fin 16, power12Expr 3 6 k = power12_r3_6 k := by decide +kernel
lemma power12_r3_7_eq : ∀ k : Fin 16, power12Expr 3 7 k = power12_r3_7 k := by decide +kernel
lemma power12_r3_8_eq : ∀ k : Fin 16, power12Expr 3 8 k = power12_r3_8 k := by decide +kernel
lemma power12_r3_9_eq : ∀ k : Fin 16, power12Expr 3 9 k = power12_r3_9 k := by decide +kernel
lemma power12_r3_10_eq : ∀ k : Fin 16, power12Expr 3 10 k = power12_r3_10 k := by decide +kernel
lemma power12_r3_11_eq : ∀ k : Fin 16, power12Expr 3 11 k = power12_r3_11 k := by decide +kernel
lemma power12_r3_12_eq : ∀ k : Fin 16, power12Expr 3 12 k = power12_r3_12 k := by decide +kernel
lemma power12_r3_13_eq : ∀ k : Fin 16, power12Expr 3 13 k = power12_r3_13 k := by decide +kernel
lemma power12_r3_14_eq : ∀ k : Fin 16, power12Expr 3 14 k = power12_r3_14 k := by decide +kernel
lemma power12_r3_15_eq : ∀ k : Fin 16, power12Expr 3 15 k = power12_r3_15 k := by decide +kernel
lemma power12_r3_eq (i k : Fin 16) : power12Expr 3 i k = power12_r3 i k := by
  fin_cases i
  · exact power12_r3_0_eq k
  · exact power12_r3_1_eq k
  · exact power12_r3_2_eq k
  · exact power12_r3_3_eq k
  · exact power12_r3_4_eq k
  · exact power12_r3_5_eq k
  · exact power12_r3_6_eq k
  · exact power12_r3_7_eq k
  · exact power12_r3_8_eq k
  · exact power12_r3_9_eq k
  · exact power12_r3_10_eq k
  · exact power12_r3_11_eq k
  · exact power12_r3_12_eq k
  · exact power12_r3_13_eq k
  · exact power12_r3_14_eq k
  · exact power12_r3_15_eq k
lemma power12_r4_0_eq : ∀ k : Fin 16, power12Expr 4 0 k = power12_r4_0 k := by decide +kernel
lemma power12_r4_1_eq : ∀ k : Fin 16, power12Expr 4 1 k = power12_r4_1 k := by decide +kernel
lemma power12_r4_2_eq : ∀ k : Fin 16, power12Expr 4 2 k = power12_r4_2 k := by decide +kernel
lemma power12_r4_3_eq : ∀ k : Fin 16, power12Expr 4 3 k = power12_r4_3 k := by decide +kernel
lemma power12_r4_4_eq : ∀ k : Fin 16, power12Expr 4 4 k = power12_r4_4 k := by decide +kernel
lemma power12_r4_5_eq : ∀ k : Fin 16, power12Expr 4 5 k = power12_r4_5 k := by decide +kernel
lemma power12_r4_6_eq : ∀ k : Fin 16, power12Expr 4 6 k = power12_r4_6 k := by decide +kernel
lemma power12_r4_7_eq : ∀ k : Fin 16, power12Expr 4 7 k = power12_r4_7 k := by decide +kernel
lemma power12_r4_8_eq : ∀ k : Fin 16, power12Expr 4 8 k = power12_r4_8 k := by decide +kernel
lemma power12_r4_9_eq : ∀ k : Fin 16, power12Expr 4 9 k = power12_r4_9 k := by decide +kernel
lemma power12_r4_10_eq : ∀ k : Fin 16, power12Expr 4 10 k = power12_r4_10 k := by decide +kernel
lemma power12_r4_11_eq : ∀ k : Fin 16, power12Expr 4 11 k = power12_r4_11 k := by decide +kernel
lemma power12_r4_12_eq : ∀ k : Fin 16, power12Expr 4 12 k = power12_r4_12 k := by decide +kernel
lemma power12_r4_13_eq : ∀ k : Fin 16, power12Expr 4 13 k = power12_r4_13 k := by decide +kernel
lemma power12_r4_14_eq : ∀ k : Fin 16, power12Expr 4 14 k = power12_r4_14 k := by decide +kernel
lemma power12_r4_15_eq : ∀ k : Fin 16, power12Expr 4 15 k = power12_r4_15 k := by decide +kernel
lemma power12_r4_eq (i k : Fin 16) : power12Expr 4 i k = power12_r4 i k := by
  fin_cases i
  · exact power12_r4_0_eq k
  · exact power12_r4_1_eq k
  · exact power12_r4_2_eq k
  · exact power12_r4_3_eq k
  · exact power12_r4_4_eq k
  · exact power12_r4_5_eq k
  · exact power12_r4_6_eq k
  · exact power12_r4_7_eq k
  · exact power12_r4_8_eq k
  · exact power12_r4_9_eq k
  · exact power12_r4_10_eq k
  · exact power12_r4_11_eq k
  · exact power12_r4_12_eq k
  · exact power12_r4_13_eq k
  · exact power12_r4_14_eq k
  · exact power12_r4_15_eq k
lemma power12_r5_0_eq : ∀ k : Fin 16, power12Expr 5 0 k = power12_r5_0 k := by decide +kernel
lemma power12_r5_1_eq : ∀ k : Fin 16, power12Expr 5 1 k = power12_r5_1 k := by decide +kernel
lemma power12_r5_2_eq : ∀ k : Fin 16, power12Expr 5 2 k = power12_r5_2 k := by decide +kernel
lemma power12_r5_3_eq : ∀ k : Fin 16, power12Expr 5 3 k = power12_r5_3 k := by decide +kernel
lemma power12_r5_4_eq : ∀ k : Fin 16, power12Expr 5 4 k = power12_r5_4 k := by decide +kernel
lemma power12_r5_5_eq : ∀ k : Fin 16, power12Expr 5 5 k = power12_r5_5 k := by decide +kernel
lemma power12_r5_6_eq : ∀ k : Fin 16, power12Expr 5 6 k = power12_r5_6 k := by decide +kernel
lemma power12_r5_7_eq : ∀ k : Fin 16, power12Expr 5 7 k = power12_r5_7 k := by decide +kernel
lemma power12_r5_8_eq : ∀ k : Fin 16, power12Expr 5 8 k = power12_r5_8 k := by decide +kernel
lemma power12_r5_9_eq : ∀ k : Fin 16, power12Expr 5 9 k = power12_r5_9 k := by decide +kernel
lemma power12_r5_10_eq : ∀ k : Fin 16, power12Expr 5 10 k = power12_r5_10 k := by decide +kernel
lemma power12_r5_11_eq : ∀ k : Fin 16, power12Expr 5 11 k = power12_r5_11 k := by decide +kernel
lemma power12_r5_12_eq : ∀ k : Fin 16, power12Expr 5 12 k = power12_r5_12 k := by decide +kernel
lemma power12_r5_13_eq : ∀ k : Fin 16, power12Expr 5 13 k = power12_r5_13 k := by decide +kernel
lemma power12_r5_14_eq : ∀ k : Fin 16, power12Expr 5 14 k = power12_r5_14 k := by decide +kernel
lemma power12_r5_15_eq : ∀ k : Fin 16, power12Expr 5 15 k = power12_r5_15 k := by decide +kernel
lemma power12_r5_eq (i k : Fin 16) : power12Expr 5 i k = power12_r5 i k := by
  fin_cases i
  · exact power12_r5_0_eq k
  · exact power12_r5_1_eq k
  · exact power12_r5_2_eq k
  · exact power12_r5_3_eq k
  · exact power12_r5_4_eq k
  · exact power12_r5_5_eq k
  · exact power12_r5_6_eq k
  · exact power12_r5_7_eq k
  · exact power12_r5_8_eq k
  · exact power12_r5_9_eq k
  · exact power12_r5_10_eq k
  · exact power12_r5_11_eq k
  · exact power12_r5_12_eq k
  · exact power12_r5_13_eq k
  · exact power12_r5_14_eq k
  · exact power12_r5_15_eq k
lemma power12_eq (j : Fin 6) (i k : Fin 16) : power12Expr j i k = power12 j i k := by
  fin_cases j
  · exact power12_r0_eq i k
  · exact power12_r1_eq i k
  · exact power12_r2_eq i k
  · exact power12_r3_eq i k
  · exact power12_r4_eq i k
  · exact power12_r5_eq i k
lemma power12_contains (j : Fin 6) (i k : Fin 16) :
    (power12 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(12:ℕ))) := by
  rw [← power12_eq]
  unfold power12Expr
  convert exp_direct_step_e (power11_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power13_r0_0_eq : ∀ k : Fin 16, power13Expr 0 0 k = power13_r0_0 k := by decide +kernel
lemma power13_r0_1_eq : ∀ k : Fin 16, power13Expr 0 1 k = power13_r0_1 k := by decide +kernel
lemma power13_r0_2_eq : ∀ k : Fin 16, power13Expr 0 2 k = power13_r0_2 k := by decide +kernel
lemma power13_r0_3_eq : ∀ k : Fin 16, power13Expr 0 3 k = power13_r0_3 k := by decide +kernel
lemma power13_r0_4_eq : ∀ k : Fin 16, power13Expr 0 4 k = power13_r0_4 k := by decide +kernel
lemma power13_r0_5_eq : ∀ k : Fin 16, power13Expr 0 5 k = power13_r0_5 k := by decide +kernel
lemma power13_r0_6_eq : ∀ k : Fin 16, power13Expr 0 6 k = power13_r0_6 k := by decide +kernel
lemma power13_r0_7_eq : ∀ k : Fin 16, power13Expr 0 7 k = power13_r0_7 k := by decide +kernel
lemma power13_r0_8_eq : ∀ k : Fin 16, power13Expr 0 8 k = power13_r0_8 k := by decide +kernel
lemma power13_r0_9_eq : ∀ k : Fin 16, power13Expr 0 9 k = power13_r0_9 k := by decide +kernel
lemma power13_r0_10_eq : ∀ k : Fin 16, power13Expr 0 10 k = power13_r0_10 k := by decide +kernel
lemma power13_r0_11_eq : ∀ k : Fin 16, power13Expr 0 11 k = power13_r0_11 k := by decide +kernel
lemma power13_r0_12_eq : ∀ k : Fin 16, power13Expr 0 12 k = power13_r0_12 k := by decide +kernel
lemma power13_r0_13_eq : ∀ k : Fin 16, power13Expr 0 13 k = power13_r0_13 k := by decide +kernel
lemma power13_r0_14_eq : ∀ k : Fin 16, power13Expr 0 14 k = power13_r0_14 k := by decide +kernel
lemma power13_r0_15_eq : ∀ k : Fin 16, power13Expr 0 15 k = power13_r0_15 k := by decide +kernel
lemma power13_r0_eq (i k : Fin 16) : power13Expr 0 i k = power13_r0 i k := by
  fin_cases i
  · exact power13_r0_0_eq k
  · exact power13_r0_1_eq k
  · exact power13_r0_2_eq k
  · exact power13_r0_3_eq k
  · exact power13_r0_4_eq k
  · exact power13_r0_5_eq k
  · exact power13_r0_6_eq k
  · exact power13_r0_7_eq k
  · exact power13_r0_8_eq k
  · exact power13_r0_9_eq k
  · exact power13_r0_10_eq k
  · exact power13_r0_11_eq k
  · exact power13_r0_12_eq k
  · exact power13_r0_13_eq k
  · exact power13_r0_14_eq k
  · exact power13_r0_15_eq k
lemma power13_r1_0_eq : ∀ k : Fin 16, power13Expr 1 0 k = power13_r1_0 k := by decide +kernel
lemma power13_r1_1_eq : ∀ k : Fin 16, power13Expr 1 1 k = power13_r1_1 k := by decide +kernel
lemma power13_r1_2_eq : ∀ k : Fin 16, power13Expr 1 2 k = power13_r1_2 k := by decide +kernel
lemma power13_r1_3_eq : ∀ k : Fin 16, power13Expr 1 3 k = power13_r1_3 k := by decide +kernel
lemma power13_r1_4_eq : ∀ k : Fin 16, power13Expr 1 4 k = power13_r1_4 k := by decide +kernel
lemma power13_r1_5_eq : ∀ k : Fin 16, power13Expr 1 5 k = power13_r1_5 k := by decide +kernel
lemma power13_r1_6_eq : ∀ k : Fin 16, power13Expr 1 6 k = power13_r1_6 k := by decide +kernel
lemma power13_r1_7_eq : ∀ k : Fin 16, power13Expr 1 7 k = power13_r1_7 k := by decide +kernel
lemma power13_r1_8_eq : ∀ k : Fin 16, power13Expr 1 8 k = power13_r1_8 k := by decide +kernel
lemma power13_r1_9_eq : ∀ k : Fin 16, power13Expr 1 9 k = power13_r1_9 k := by decide +kernel
lemma power13_r1_10_eq : ∀ k : Fin 16, power13Expr 1 10 k = power13_r1_10 k := by decide +kernel
lemma power13_r1_11_eq : ∀ k : Fin 16, power13Expr 1 11 k = power13_r1_11 k := by decide +kernel
lemma power13_r1_12_eq : ∀ k : Fin 16, power13Expr 1 12 k = power13_r1_12 k := by decide +kernel
lemma power13_r1_13_eq : ∀ k : Fin 16, power13Expr 1 13 k = power13_r1_13 k := by decide +kernel
lemma power13_r1_14_eq : ∀ k : Fin 16, power13Expr 1 14 k = power13_r1_14 k := by decide +kernel
lemma power13_r1_15_eq : ∀ k : Fin 16, power13Expr 1 15 k = power13_r1_15 k := by decide +kernel
lemma power13_r1_eq (i k : Fin 16) : power13Expr 1 i k = power13_r1 i k := by
  fin_cases i
  · exact power13_r1_0_eq k
  · exact power13_r1_1_eq k
  · exact power13_r1_2_eq k
  · exact power13_r1_3_eq k
  · exact power13_r1_4_eq k
  · exact power13_r1_5_eq k
  · exact power13_r1_6_eq k
  · exact power13_r1_7_eq k
  · exact power13_r1_8_eq k
  · exact power13_r1_9_eq k
  · exact power13_r1_10_eq k
  · exact power13_r1_11_eq k
  · exact power13_r1_12_eq k
  · exact power13_r1_13_eq k
  · exact power13_r1_14_eq k
  · exact power13_r1_15_eq k
lemma power13_r2_0_eq : ∀ k : Fin 16, power13Expr 2 0 k = power13_r2_0 k := by decide +kernel
lemma power13_r2_1_eq : ∀ k : Fin 16, power13Expr 2 1 k = power13_r2_1 k := by decide +kernel
lemma power13_r2_2_eq : ∀ k : Fin 16, power13Expr 2 2 k = power13_r2_2 k := by decide +kernel
lemma power13_r2_3_eq : ∀ k : Fin 16, power13Expr 2 3 k = power13_r2_3 k := by decide +kernel
lemma power13_r2_4_eq : ∀ k : Fin 16, power13Expr 2 4 k = power13_r2_4 k := by decide +kernel
lemma power13_r2_5_eq : ∀ k : Fin 16, power13Expr 2 5 k = power13_r2_5 k := by decide +kernel
lemma power13_r2_6_eq : ∀ k : Fin 16, power13Expr 2 6 k = power13_r2_6 k := by decide +kernel
lemma power13_r2_7_eq : ∀ k : Fin 16, power13Expr 2 7 k = power13_r2_7 k := by decide +kernel
lemma power13_r2_8_eq : ∀ k : Fin 16, power13Expr 2 8 k = power13_r2_8 k := by decide +kernel
lemma power13_r2_9_eq : ∀ k : Fin 16, power13Expr 2 9 k = power13_r2_9 k := by decide +kernel
lemma power13_r2_10_eq : ∀ k : Fin 16, power13Expr 2 10 k = power13_r2_10 k := by decide +kernel
lemma power13_r2_11_eq : ∀ k : Fin 16, power13Expr 2 11 k = power13_r2_11 k := by decide +kernel
lemma power13_r2_12_eq : ∀ k : Fin 16, power13Expr 2 12 k = power13_r2_12 k := by decide +kernel
lemma power13_r2_13_eq : ∀ k : Fin 16, power13Expr 2 13 k = power13_r2_13 k := by decide +kernel
lemma power13_r2_14_eq : ∀ k : Fin 16, power13Expr 2 14 k = power13_r2_14 k := by decide +kernel
lemma power13_r2_15_eq : ∀ k : Fin 16, power13Expr 2 15 k = power13_r2_15 k := by decide +kernel
lemma power13_r2_eq (i k : Fin 16) : power13Expr 2 i k = power13_r2 i k := by
  fin_cases i
  · exact power13_r2_0_eq k
  · exact power13_r2_1_eq k
  · exact power13_r2_2_eq k
  · exact power13_r2_3_eq k
  · exact power13_r2_4_eq k
  · exact power13_r2_5_eq k
  · exact power13_r2_6_eq k
  · exact power13_r2_7_eq k
  · exact power13_r2_8_eq k
  · exact power13_r2_9_eq k
  · exact power13_r2_10_eq k
  · exact power13_r2_11_eq k
  · exact power13_r2_12_eq k
  · exact power13_r2_13_eq k
  · exact power13_r2_14_eq k
  · exact power13_r2_15_eq k
lemma power13_r3_0_eq : ∀ k : Fin 16, power13Expr 3 0 k = power13_r3_0 k := by decide +kernel
lemma power13_r3_1_eq : ∀ k : Fin 16, power13Expr 3 1 k = power13_r3_1 k := by decide +kernel
lemma power13_r3_2_eq : ∀ k : Fin 16, power13Expr 3 2 k = power13_r3_2 k := by decide +kernel
lemma power13_r3_3_eq : ∀ k : Fin 16, power13Expr 3 3 k = power13_r3_3 k := by decide +kernel
lemma power13_r3_4_eq : ∀ k : Fin 16, power13Expr 3 4 k = power13_r3_4 k := by decide +kernel
lemma power13_r3_5_eq : ∀ k : Fin 16, power13Expr 3 5 k = power13_r3_5 k := by decide +kernel
lemma power13_r3_6_eq : ∀ k : Fin 16, power13Expr 3 6 k = power13_r3_6 k := by decide +kernel
lemma power13_r3_7_eq : ∀ k : Fin 16, power13Expr 3 7 k = power13_r3_7 k := by decide +kernel
lemma power13_r3_8_eq : ∀ k : Fin 16, power13Expr 3 8 k = power13_r3_8 k := by decide +kernel
lemma power13_r3_9_eq : ∀ k : Fin 16, power13Expr 3 9 k = power13_r3_9 k := by decide +kernel
lemma power13_r3_10_eq : ∀ k : Fin 16, power13Expr 3 10 k = power13_r3_10 k := by decide +kernel
lemma power13_r3_11_eq : ∀ k : Fin 16, power13Expr 3 11 k = power13_r3_11 k := by decide +kernel
lemma power13_r3_12_eq : ∀ k : Fin 16, power13Expr 3 12 k = power13_r3_12 k := by decide +kernel
lemma power13_r3_13_eq : ∀ k : Fin 16, power13Expr 3 13 k = power13_r3_13 k := by decide +kernel
lemma power13_r3_14_eq : ∀ k : Fin 16, power13Expr 3 14 k = power13_r3_14 k := by decide +kernel
lemma power13_r3_15_eq : ∀ k : Fin 16, power13Expr 3 15 k = power13_r3_15 k := by decide +kernel
lemma power13_r3_eq (i k : Fin 16) : power13Expr 3 i k = power13_r3 i k := by
  fin_cases i
  · exact power13_r3_0_eq k
  · exact power13_r3_1_eq k
  · exact power13_r3_2_eq k
  · exact power13_r3_3_eq k
  · exact power13_r3_4_eq k
  · exact power13_r3_5_eq k
  · exact power13_r3_6_eq k
  · exact power13_r3_7_eq k
  · exact power13_r3_8_eq k
  · exact power13_r3_9_eq k
  · exact power13_r3_10_eq k
  · exact power13_r3_11_eq k
  · exact power13_r3_12_eq k
  · exact power13_r3_13_eq k
  · exact power13_r3_14_eq k
  · exact power13_r3_15_eq k
lemma power13_r4_0_eq : ∀ k : Fin 16, power13Expr 4 0 k = power13_r4_0 k := by decide +kernel
lemma power13_r4_1_eq : ∀ k : Fin 16, power13Expr 4 1 k = power13_r4_1 k := by decide +kernel
lemma power13_r4_2_eq : ∀ k : Fin 16, power13Expr 4 2 k = power13_r4_2 k := by decide +kernel
lemma power13_r4_3_eq : ∀ k : Fin 16, power13Expr 4 3 k = power13_r4_3 k := by decide +kernel
lemma power13_r4_4_eq : ∀ k : Fin 16, power13Expr 4 4 k = power13_r4_4 k := by decide +kernel
lemma power13_r4_5_eq : ∀ k : Fin 16, power13Expr 4 5 k = power13_r4_5 k := by decide +kernel
lemma power13_r4_6_eq : ∀ k : Fin 16, power13Expr 4 6 k = power13_r4_6 k := by decide +kernel
lemma power13_r4_7_eq : ∀ k : Fin 16, power13Expr 4 7 k = power13_r4_7 k := by decide +kernel
lemma power13_r4_8_eq : ∀ k : Fin 16, power13Expr 4 8 k = power13_r4_8 k := by decide +kernel
lemma power13_r4_9_eq : ∀ k : Fin 16, power13Expr 4 9 k = power13_r4_9 k := by decide +kernel
lemma power13_r4_10_eq : ∀ k : Fin 16, power13Expr 4 10 k = power13_r4_10 k := by decide +kernel
lemma power13_r4_11_eq : ∀ k : Fin 16, power13Expr 4 11 k = power13_r4_11 k := by decide +kernel
lemma power13_r4_12_eq : ∀ k : Fin 16, power13Expr 4 12 k = power13_r4_12 k := by decide +kernel
lemma power13_r4_13_eq : ∀ k : Fin 16, power13Expr 4 13 k = power13_r4_13 k := by decide +kernel
lemma power13_r4_14_eq : ∀ k : Fin 16, power13Expr 4 14 k = power13_r4_14 k := by decide +kernel
lemma power13_r4_15_eq : ∀ k : Fin 16, power13Expr 4 15 k = power13_r4_15 k := by decide +kernel
lemma power13_r4_eq (i k : Fin 16) : power13Expr 4 i k = power13_r4 i k := by
  fin_cases i
  · exact power13_r4_0_eq k
  · exact power13_r4_1_eq k
  · exact power13_r4_2_eq k
  · exact power13_r4_3_eq k
  · exact power13_r4_4_eq k
  · exact power13_r4_5_eq k
  · exact power13_r4_6_eq k
  · exact power13_r4_7_eq k
  · exact power13_r4_8_eq k
  · exact power13_r4_9_eq k
  · exact power13_r4_10_eq k
  · exact power13_r4_11_eq k
  · exact power13_r4_12_eq k
  · exact power13_r4_13_eq k
  · exact power13_r4_14_eq k
  · exact power13_r4_15_eq k
lemma power13_r5_0_eq : ∀ k : Fin 16, power13Expr 5 0 k = power13_r5_0 k := by decide +kernel
lemma power13_r5_1_eq : ∀ k : Fin 16, power13Expr 5 1 k = power13_r5_1 k := by decide +kernel
lemma power13_r5_2_eq : ∀ k : Fin 16, power13Expr 5 2 k = power13_r5_2 k := by decide +kernel
lemma power13_r5_3_eq : ∀ k : Fin 16, power13Expr 5 3 k = power13_r5_3 k := by decide +kernel
lemma power13_r5_4_eq : ∀ k : Fin 16, power13Expr 5 4 k = power13_r5_4 k := by decide +kernel
lemma power13_r5_5_eq : ∀ k : Fin 16, power13Expr 5 5 k = power13_r5_5 k := by decide +kernel
lemma power13_r5_6_eq : ∀ k : Fin 16, power13Expr 5 6 k = power13_r5_6 k := by decide +kernel
lemma power13_r5_7_eq : ∀ k : Fin 16, power13Expr 5 7 k = power13_r5_7 k := by decide +kernel
lemma power13_r5_8_eq : ∀ k : Fin 16, power13Expr 5 8 k = power13_r5_8 k := by decide +kernel
lemma power13_r5_9_eq : ∀ k : Fin 16, power13Expr 5 9 k = power13_r5_9 k := by decide +kernel
lemma power13_r5_10_eq : ∀ k : Fin 16, power13Expr 5 10 k = power13_r5_10 k := by decide +kernel
lemma power13_r5_11_eq : ∀ k : Fin 16, power13Expr 5 11 k = power13_r5_11 k := by decide +kernel
lemma power13_r5_12_eq : ∀ k : Fin 16, power13Expr 5 12 k = power13_r5_12 k := by decide +kernel
lemma power13_r5_13_eq : ∀ k : Fin 16, power13Expr 5 13 k = power13_r5_13 k := by decide +kernel
lemma power13_r5_14_eq : ∀ k : Fin 16, power13Expr 5 14 k = power13_r5_14 k := by decide +kernel
lemma power13_r5_15_eq : ∀ k : Fin 16, power13Expr 5 15 k = power13_r5_15 k := by decide +kernel
lemma power13_r5_eq (i k : Fin 16) : power13Expr 5 i k = power13_r5 i k := by
  fin_cases i
  · exact power13_r5_0_eq k
  · exact power13_r5_1_eq k
  · exact power13_r5_2_eq k
  · exact power13_r5_3_eq k
  · exact power13_r5_4_eq k
  · exact power13_r5_5_eq k
  · exact power13_r5_6_eq k
  · exact power13_r5_7_eq k
  · exact power13_r5_8_eq k
  · exact power13_r5_9_eq k
  · exact power13_r5_10_eq k
  · exact power13_r5_11_eq k
  · exact power13_r5_12_eq k
  · exact power13_r5_13_eq k
  · exact power13_r5_14_eq k
  · exact power13_r5_15_eq k
lemma power13_eq (j : Fin 6) (i k : Fin 16) : power13Expr j i k = power13 j i k := by
  fin_cases j
  · exact power13_r0_eq i k
  · exact power13_r1_eq i k
  · exact power13_r2_eq i k
  · exact power13_r3_eq i k
  · exact power13_r4_eq i k
  · exact power13_r5_eq i k
lemma power13_contains_e_oai (j : Fin 6) (i k : Fin 16) :
    (power13 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(13:ℕ))) := by
  rw [← power13_eq]
  unfold power13Expr
  convert exp_direct_step_e (power12_contains j i k) (gridRows_contains_e j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.power13_contains_e_oai := @OAI.SharpPlanar.CachedData.power13_contains_e_oai
