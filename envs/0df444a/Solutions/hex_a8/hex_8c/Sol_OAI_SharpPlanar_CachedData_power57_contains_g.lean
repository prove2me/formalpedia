-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.power57_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T09:24:21.170191+00:00
-- url     : https://prove2.me/submissions/f1bdc015-fc7e-4bfe-a702-c71122b30eaf

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_90.hex_75.Def_OAIQ098G331
import Definitions.hex_c5.hex_03.Def_OAIQ098G332
import Theorems.hex_40.hex_67.Thm_OAI_SharpPlanar_CachedData_power54_contains_g
import Theorems.hex_95.hex_d8.Thm_OAI_SharpPlanar_IntegerBasis_exp_direct_step_g
import Theorems.hex_42.hex_df.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Powers60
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
lemma power55_r0_0_eq : ∀ k : Fin 16, power55Expr 0 0 k = power55_r0_0 k := by decide +kernel
lemma power55_r0_1_eq : ∀ k : Fin 16, power55Expr 0 1 k = power55_r0_1 k := by decide +kernel
lemma power55_r0_2_eq : ∀ k : Fin 16, power55Expr 0 2 k = power55_r0_2 k := by decide +kernel
lemma power55_r0_3_eq : ∀ k : Fin 16, power55Expr 0 3 k = power55_r0_3 k := by decide +kernel
lemma power55_r0_4_eq : ∀ k : Fin 16, power55Expr 0 4 k = power55_r0_4 k := by decide +kernel
lemma power55_r0_5_eq : ∀ k : Fin 16, power55Expr 0 5 k = power55_r0_5 k := by decide +kernel
lemma power55_r0_6_eq : ∀ k : Fin 16, power55Expr 0 6 k = power55_r0_6 k := by decide +kernel
lemma power55_r0_7_eq : ∀ k : Fin 16, power55Expr 0 7 k = power55_r0_7 k := by decide +kernel
lemma power55_r0_8_eq : ∀ k : Fin 16, power55Expr 0 8 k = power55_r0_8 k := by decide +kernel
lemma power55_r0_9_eq : ∀ k : Fin 16, power55Expr 0 9 k = power55_r0_9 k := by decide +kernel
lemma power55_r0_10_eq : ∀ k : Fin 16, power55Expr 0 10 k = power55_r0_10 k := by decide +kernel
lemma power55_r0_11_eq : ∀ k : Fin 16, power55Expr 0 11 k = power55_r0_11 k := by decide +kernel
lemma power55_r0_12_eq : ∀ k : Fin 16, power55Expr 0 12 k = power55_r0_12 k := by decide +kernel
lemma power55_r0_13_eq : ∀ k : Fin 16, power55Expr 0 13 k = power55_r0_13 k := by decide +kernel
lemma power55_r0_14_eq : ∀ k : Fin 16, power55Expr 0 14 k = power55_r0_14 k := by decide +kernel
lemma power55_r0_15_eq : ∀ k : Fin 16, power55Expr 0 15 k = power55_r0_15 k := by decide +kernel
lemma power55_r0_eq (i k : Fin 16) : power55Expr 0 i k = power55_r0 i k := by
  fin_cases i
  · exact power55_r0_0_eq k
  · exact power55_r0_1_eq k
  · exact power55_r0_2_eq k
  · exact power55_r0_3_eq k
  · exact power55_r0_4_eq k
  · exact power55_r0_5_eq k
  · exact power55_r0_6_eq k
  · exact power55_r0_7_eq k
  · exact power55_r0_8_eq k
  · exact power55_r0_9_eq k
  · exact power55_r0_10_eq k
  · exact power55_r0_11_eq k
  · exact power55_r0_12_eq k
  · exact power55_r0_13_eq k
  · exact power55_r0_14_eq k
  · exact power55_r0_15_eq k
lemma power55_r1_0_eq : ∀ k : Fin 16, power55Expr 1 0 k = power55_r1_0 k := by decide +kernel
lemma power55_r1_1_eq : ∀ k : Fin 16, power55Expr 1 1 k = power55_r1_1 k := by decide +kernel
lemma power55_r1_2_eq : ∀ k : Fin 16, power55Expr 1 2 k = power55_r1_2 k := by decide +kernel
lemma power55_r1_3_eq : ∀ k : Fin 16, power55Expr 1 3 k = power55_r1_3 k := by decide +kernel
lemma power55_r1_4_eq : ∀ k : Fin 16, power55Expr 1 4 k = power55_r1_4 k := by decide +kernel
lemma power55_r1_5_eq : ∀ k : Fin 16, power55Expr 1 5 k = power55_r1_5 k := by decide +kernel
lemma power55_r1_6_eq : ∀ k : Fin 16, power55Expr 1 6 k = power55_r1_6 k := by decide +kernel
lemma power55_r1_7_eq : ∀ k : Fin 16, power55Expr 1 7 k = power55_r1_7 k := by decide +kernel
lemma power55_r1_8_eq : ∀ k : Fin 16, power55Expr 1 8 k = power55_r1_8 k := by decide +kernel
lemma power55_r1_9_eq : ∀ k : Fin 16, power55Expr 1 9 k = power55_r1_9 k := by decide +kernel
lemma power55_r1_10_eq : ∀ k : Fin 16, power55Expr 1 10 k = power55_r1_10 k := by decide +kernel
lemma power55_r1_11_eq : ∀ k : Fin 16, power55Expr 1 11 k = power55_r1_11 k := by decide +kernel
lemma power55_r1_12_eq : ∀ k : Fin 16, power55Expr 1 12 k = power55_r1_12 k := by decide +kernel
lemma power55_r1_13_eq : ∀ k : Fin 16, power55Expr 1 13 k = power55_r1_13 k := by decide +kernel
lemma power55_r1_14_eq : ∀ k : Fin 16, power55Expr 1 14 k = power55_r1_14 k := by decide +kernel
lemma power55_r1_15_eq : ∀ k : Fin 16, power55Expr 1 15 k = power55_r1_15 k := by decide +kernel
lemma power55_r1_eq (i k : Fin 16) : power55Expr 1 i k = power55_r1 i k := by
  fin_cases i
  · exact power55_r1_0_eq k
  · exact power55_r1_1_eq k
  · exact power55_r1_2_eq k
  · exact power55_r1_3_eq k
  · exact power55_r1_4_eq k
  · exact power55_r1_5_eq k
  · exact power55_r1_6_eq k
  · exact power55_r1_7_eq k
  · exact power55_r1_8_eq k
  · exact power55_r1_9_eq k
  · exact power55_r1_10_eq k
  · exact power55_r1_11_eq k
  · exact power55_r1_12_eq k
  · exact power55_r1_13_eq k
  · exact power55_r1_14_eq k
  · exact power55_r1_15_eq k
lemma power55_r2_0_eq : ∀ k : Fin 16, power55Expr 2 0 k = power55_r2_0 k := by decide +kernel
lemma power55_r2_1_eq : ∀ k : Fin 16, power55Expr 2 1 k = power55_r2_1 k := by decide +kernel
lemma power55_r2_2_eq : ∀ k : Fin 16, power55Expr 2 2 k = power55_r2_2 k := by decide +kernel
lemma power55_r2_3_eq : ∀ k : Fin 16, power55Expr 2 3 k = power55_r2_3 k := by decide +kernel
lemma power55_r2_4_eq : ∀ k : Fin 16, power55Expr 2 4 k = power55_r2_4 k := by decide +kernel
lemma power55_r2_5_eq : ∀ k : Fin 16, power55Expr 2 5 k = power55_r2_5 k := by decide +kernel
lemma power55_r2_6_eq : ∀ k : Fin 16, power55Expr 2 6 k = power55_r2_6 k := by decide +kernel
lemma power55_r2_7_eq : ∀ k : Fin 16, power55Expr 2 7 k = power55_r2_7 k := by decide +kernel
lemma power55_r2_8_eq : ∀ k : Fin 16, power55Expr 2 8 k = power55_r2_8 k := by decide +kernel
lemma power55_r2_9_eq : ∀ k : Fin 16, power55Expr 2 9 k = power55_r2_9 k := by decide +kernel
lemma power55_r2_10_eq : ∀ k : Fin 16, power55Expr 2 10 k = power55_r2_10 k := by decide +kernel
lemma power55_r2_11_eq : ∀ k : Fin 16, power55Expr 2 11 k = power55_r2_11 k := by decide +kernel
lemma power55_r2_12_eq : ∀ k : Fin 16, power55Expr 2 12 k = power55_r2_12 k := by decide +kernel
lemma power55_r2_13_eq : ∀ k : Fin 16, power55Expr 2 13 k = power55_r2_13 k := by decide +kernel
lemma power55_r2_14_eq : ∀ k : Fin 16, power55Expr 2 14 k = power55_r2_14 k := by decide +kernel
lemma power55_r2_15_eq : ∀ k : Fin 16, power55Expr 2 15 k = power55_r2_15 k := by decide +kernel
lemma power55_r2_eq (i k : Fin 16) : power55Expr 2 i k = power55_r2 i k := by
  fin_cases i
  · exact power55_r2_0_eq k
  · exact power55_r2_1_eq k
  · exact power55_r2_2_eq k
  · exact power55_r2_3_eq k
  · exact power55_r2_4_eq k
  · exact power55_r2_5_eq k
  · exact power55_r2_6_eq k
  · exact power55_r2_7_eq k
  · exact power55_r2_8_eq k
  · exact power55_r2_9_eq k
  · exact power55_r2_10_eq k
  · exact power55_r2_11_eq k
  · exact power55_r2_12_eq k
  · exact power55_r2_13_eq k
  · exact power55_r2_14_eq k
  · exact power55_r2_15_eq k
lemma power55_r3_0_eq : ∀ k : Fin 16, power55Expr 3 0 k = power55_r3_0 k := by decide +kernel
lemma power55_r3_1_eq : ∀ k : Fin 16, power55Expr 3 1 k = power55_r3_1 k := by decide +kernel
lemma power55_r3_2_eq : ∀ k : Fin 16, power55Expr 3 2 k = power55_r3_2 k := by decide +kernel
lemma power55_r3_3_eq : ∀ k : Fin 16, power55Expr 3 3 k = power55_r3_3 k := by decide +kernel
lemma power55_r3_4_eq : ∀ k : Fin 16, power55Expr 3 4 k = power55_r3_4 k := by decide +kernel
lemma power55_r3_5_eq : ∀ k : Fin 16, power55Expr 3 5 k = power55_r3_5 k := by decide +kernel
lemma power55_r3_6_eq : ∀ k : Fin 16, power55Expr 3 6 k = power55_r3_6 k := by decide +kernel
lemma power55_r3_7_eq : ∀ k : Fin 16, power55Expr 3 7 k = power55_r3_7 k := by decide +kernel
lemma power55_r3_8_eq : ∀ k : Fin 16, power55Expr 3 8 k = power55_r3_8 k := by decide +kernel
lemma power55_r3_9_eq : ∀ k : Fin 16, power55Expr 3 9 k = power55_r3_9 k := by decide +kernel
lemma power55_r3_10_eq : ∀ k : Fin 16, power55Expr 3 10 k = power55_r3_10 k := by decide +kernel
lemma power55_r3_11_eq : ∀ k : Fin 16, power55Expr 3 11 k = power55_r3_11 k := by decide +kernel
lemma power55_r3_12_eq : ∀ k : Fin 16, power55Expr 3 12 k = power55_r3_12 k := by decide +kernel
lemma power55_r3_13_eq : ∀ k : Fin 16, power55Expr 3 13 k = power55_r3_13 k := by decide +kernel
lemma power55_r3_14_eq : ∀ k : Fin 16, power55Expr 3 14 k = power55_r3_14 k := by decide +kernel
lemma power55_r3_15_eq : ∀ k : Fin 16, power55Expr 3 15 k = power55_r3_15 k := by decide +kernel
lemma power55_r3_eq (i k : Fin 16) : power55Expr 3 i k = power55_r3 i k := by
  fin_cases i
  · exact power55_r3_0_eq k
  · exact power55_r3_1_eq k
  · exact power55_r3_2_eq k
  · exact power55_r3_3_eq k
  · exact power55_r3_4_eq k
  · exact power55_r3_5_eq k
  · exact power55_r3_6_eq k
  · exact power55_r3_7_eq k
  · exact power55_r3_8_eq k
  · exact power55_r3_9_eq k
  · exact power55_r3_10_eq k
  · exact power55_r3_11_eq k
  · exact power55_r3_12_eq k
  · exact power55_r3_13_eq k
  · exact power55_r3_14_eq k
  · exact power55_r3_15_eq k
lemma power55_r4_0_eq : ∀ k : Fin 16, power55Expr 4 0 k = power55_r4_0 k := by decide +kernel
lemma power55_r4_1_eq : ∀ k : Fin 16, power55Expr 4 1 k = power55_r4_1 k := by decide +kernel
lemma power55_r4_2_eq : ∀ k : Fin 16, power55Expr 4 2 k = power55_r4_2 k := by decide +kernel
lemma power55_r4_3_eq : ∀ k : Fin 16, power55Expr 4 3 k = power55_r4_3 k := by decide +kernel
lemma power55_r4_4_eq : ∀ k : Fin 16, power55Expr 4 4 k = power55_r4_4 k := by decide +kernel
lemma power55_r4_5_eq : ∀ k : Fin 16, power55Expr 4 5 k = power55_r4_5 k := by decide +kernel
lemma power55_r4_6_eq : ∀ k : Fin 16, power55Expr 4 6 k = power55_r4_6 k := by decide +kernel
lemma power55_r4_7_eq : ∀ k : Fin 16, power55Expr 4 7 k = power55_r4_7 k := by decide +kernel
lemma power55_r4_8_eq : ∀ k : Fin 16, power55Expr 4 8 k = power55_r4_8 k := by decide +kernel
lemma power55_r4_9_eq : ∀ k : Fin 16, power55Expr 4 9 k = power55_r4_9 k := by decide +kernel
lemma power55_r4_10_eq : ∀ k : Fin 16, power55Expr 4 10 k = power55_r4_10 k := by decide +kernel
lemma power55_r4_11_eq : ∀ k : Fin 16, power55Expr 4 11 k = power55_r4_11 k := by decide +kernel
lemma power55_r4_12_eq : ∀ k : Fin 16, power55Expr 4 12 k = power55_r4_12 k := by decide +kernel
lemma power55_r4_13_eq : ∀ k : Fin 16, power55Expr 4 13 k = power55_r4_13 k := by decide +kernel
lemma power55_r4_14_eq : ∀ k : Fin 16, power55Expr 4 14 k = power55_r4_14 k := by decide +kernel
lemma power55_r4_15_eq : ∀ k : Fin 16, power55Expr 4 15 k = power55_r4_15 k := by decide +kernel
lemma power55_r4_eq (i k : Fin 16) : power55Expr 4 i k = power55_r4 i k := by
  fin_cases i
  · exact power55_r4_0_eq k
  · exact power55_r4_1_eq k
  · exact power55_r4_2_eq k
  · exact power55_r4_3_eq k
  · exact power55_r4_4_eq k
  · exact power55_r4_5_eq k
  · exact power55_r4_6_eq k
  · exact power55_r4_7_eq k
  · exact power55_r4_8_eq k
  · exact power55_r4_9_eq k
  · exact power55_r4_10_eq k
  · exact power55_r4_11_eq k
  · exact power55_r4_12_eq k
  · exact power55_r4_13_eq k
  · exact power55_r4_14_eq k
  · exact power55_r4_15_eq k
lemma power55_r5_0_eq : ∀ k : Fin 16, power55Expr 5 0 k = power55_r5_0 k := by decide +kernel
lemma power55_r5_1_eq : ∀ k : Fin 16, power55Expr 5 1 k = power55_r5_1 k := by decide +kernel
lemma power55_r5_2_eq : ∀ k : Fin 16, power55Expr 5 2 k = power55_r5_2 k := by decide +kernel
lemma power55_r5_3_eq : ∀ k : Fin 16, power55Expr 5 3 k = power55_r5_3 k := by decide +kernel
lemma power55_r5_4_eq : ∀ k : Fin 16, power55Expr 5 4 k = power55_r5_4 k := by decide +kernel
lemma power55_r5_5_eq : ∀ k : Fin 16, power55Expr 5 5 k = power55_r5_5 k := by decide +kernel
lemma power55_r5_6_eq : ∀ k : Fin 16, power55Expr 5 6 k = power55_r5_6 k := by decide +kernel
lemma power55_r5_7_eq : ∀ k : Fin 16, power55Expr 5 7 k = power55_r5_7 k := by decide +kernel
lemma power55_r5_8_eq : ∀ k : Fin 16, power55Expr 5 8 k = power55_r5_8 k := by decide +kernel
lemma power55_r5_9_eq : ∀ k : Fin 16, power55Expr 5 9 k = power55_r5_9 k := by decide +kernel
lemma power55_r5_10_eq : ∀ k : Fin 16, power55Expr 5 10 k = power55_r5_10 k := by decide +kernel
lemma power55_r5_11_eq : ∀ k : Fin 16, power55Expr 5 11 k = power55_r5_11 k := by decide +kernel
lemma power55_r5_12_eq : ∀ k : Fin 16, power55Expr 5 12 k = power55_r5_12 k := by decide +kernel
lemma power55_r5_13_eq : ∀ k : Fin 16, power55Expr 5 13 k = power55_r5_13 k := by decide +kernel
lemma power55_r5_14_eq : ∀ k : Fin 16, power55Expr 5 14 k = power55_r5_14 k := by decide +kernel
lemma power55_r5_15_eq : ∀ k : Fin 16, power55Expr 5 15 k = power55_r5_15 k := by decide +kernel
lemma power55_r5_eq (i k : Fin 16) : power55Expr 5 i k = power55_r5 i k := by
  fin_cases i
  · exact power55_r5_0_eq k
  · exact power55_r5_1_eq k
  · exact power55_r5_2_eq k
  · exact power55_r5_3_eq k
  · exact power55_r5_4_eq k
  · exact power55_r5_5_eq k
  · exact power55_r5_6_eq k
  · exact power55_r5_7_eq k
  · exact power55_r5_8_eq k
  · exact power55_r5_9_eq k
  · exact power55_r5_10_eq k
  · exact power55_r5_11_eq k
  · exact power55_r5_12_eq k
  · exact power55_r5_13_eq k
  · exact power55_r5_14_eq k
  · exact power55_r5_15_eq k
lemma power55_eq (j : Fin 6) (i k : Fin 16) : power55Expr j i k = power55 j i k := by
  fin_cases j
  · exact power55_r0_eq i k
  · exact power55_r1_eq i k
  · exact power55_r2_eq i k
  · exact power55_r3_eq i k
  · exact power55_r4_eq i k
  · exact power55_r5_eq i k
lemma power55_contains (j : Fin 6) (i k : Fin 16) :
    (power55 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(55:ℕ))) := by
  rw [← power55_eq]
  unfold power55Expr
  convert exp_direct_step_g (power54_contains_g j i k) (gridRows_contains_g j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power56_r0_0_eq : ∀ k : Fin 16, power56Expr 0 0 k = power56_r0_0 k := by decide +kernel
lemma power56_r0_1_eq : ∀ k : Fin 16, power56Expr 0 1 k = power56_r0_1 k := by decide +kernel
lemma power56_r0_2_eq : ∀ k : Fin 16, power56Expr 0 2 k = power56_r0_2 k := by decide +kernel
lemma power56_r0_3_eq : ∀ k : Fin 16, power56Expr 0 3 k = power56_r0_3 k := by decide +kernel
lemma power56_r0_4_eq : ∀ k : Fin 16, power56Expr 0 4 k = power56_r0_4 k := by decide +kernel
lemma power56_r0_5_eq : ∀ k : Fin 16, power56Expr 0 5 k = power56_r0_5 k := by decide +kernel
lemma power56_r0_6_eq : ∀ k : Fin 16, power56Expr 0 6 k = power56_r0_6 k := by decide +kernel
lemma power56_r0_7_eq : ∀ k : Fin 16, power56Expr 0 7 k = power56_r0_7 k := by decide +kernel
lemma power56_r0_8_eq : ∀ k : Fin 16, power56Expr 0 8 k = power56_r0_8 k := by decide +kernel
lemma power56_r0_9_eq : ∀ k : Fin 16, power56Expr 0 9 k = power56_r0_9 k := by decide +kernel
lemma power56_r0_10_eq : ∀ k : Fin 16, power56Expr 0 10 k = power56_r0_10 k := by decide +kernel
lemma power56_r0_11_eq : ∀ k : Fin 16, power56Expr 0 11 k = power56_r0_11 k := by decide +kernel
lemma power56_r0_12_eq : ∀ k : Fin 16, power56Expr 0 12 k = power56_r0_12 k := by decide +kernel
lemma power56_r0_13_eq : ∀ k : Fin 16, power56Expr 0 13 k = power56_r0_13 k := by decide +kernel
lemma power56_r0_14_eq : ∀ k : Fin 16, power56Expr 0 14 k = power56_r0_14 k := by decide +kernel
lemma power56_r0_15_eq : ∀ k : Fin 16, power56Expr 0 15 k = power56_r0_15 k := by decide +kernel
lemma power56_r0_eq (i k : Fin 16) : power56Expr 0 i k = power56_r0 i k := by
  fin_cases i
  · exact power56_r0_0_eq k
  · exact power56_r0_1_eq k
  · exact power56_r0_2_eq k
  · exact power56_r0_3_eq k
  · exact power56_r0_4_eq k
  · exact power56_r0_5_eq k
  · exact power56_r0_6_eq k
  · exact power56_r0_7_eq k
  · exact power56_r0_8_eq k
  · exact power56_r0_9_eq k
  · exact power56_r0_10_eq k
  · exact power56_r0_11_eq k
  · exact power56_r0_12_eq k
  · exact power56_r0_13_eq k
  · exact power56_r0_14_eq k
  · exact power56_r0_15_eq k
lemma power56_r1_0_eq : ∀ k : Fin 16, power56Expr 1 0 k = power56_r1_0 k := by decide +kernel
lemma power56_r1_1_eq : ∀ k : Fin 16, power56Expr 1 1 k = power56_r1_1 k := by decide +kernel
lemma power56_r1_2_eq : ∀ k : Fin 16, power56Expr 1 2 k = power56_r1_2 k := by decide +kernel
lemma power56_r1_3_eq : ∀ k : Fin 16, power56Expr 1 3 k = power56_r1_3 k := by decide +kernel
lemma power56_r1_4_eq : ∀ k : Fin 16, power56Expr 1 4 k = power56_r1_4 k := by decide +kernel
lemma power56_r1_5_eq : ∀ k : Fin 16, power56Expr 1 5 k = power56_r1_5 k := by decide +kernel
lemma power56_r1_6_eq : ∀ k : Fin 16, power56Expr 1 6 k = power56_r1_6 k := by decide +kernel
lemma power56_r1_7_eq : ∀ k : Fin 16, power56Expr 1 7 k = power56_r1_7 k := by decide +kernel
lemma power56_r1_8_eq : ∀ k : Fin 16, power56Expr 1 8 k = power56_r1_8 k := by decide +kernel
lemma power56_r1_9_eq : ∀ k : Fin 16, power56Expr 1 9 k = power56_r1_9 k := by decide +kernel
lemma power56_r1_10_eq : ∀ k : Fin 16, power56Expr 1 10 k = power56_r1_10 k := by decide +kernel
lemma power56_r1_11_eq : ∀ k : Fin 16, power56Expr 1 11 k = power56_r1_11 k := by decide +kernel
lemma power56_r1_12_eq : ∀ k : Fin 16, power56Expr 1 12 k = power56_r1_12 k := by decide +kernel
lemma power56_r1_13_eq : ∀ k : Fin 16, power56Expr 1 13 k = power56_r1_13 k := by decide +kernel
lemma power56_r1_14_eq : ∀ k : Fin 16, power56Expr 1 14 k = power56_r1_14 k := by decide +kernel
lemma power56_r1_15_eq : ∀ k : Fin 16, power56Expr 1 15 k = power56_r1_15 k := by decide +kernel
lemma power56_r1_eq (i k : Fin 16) : power56Expr 1 i k = power56_r1 i k := by
  fin_cases i
  · exact power56_r1_0_eq k
  · exact power56_r1_1_eq k
  · exact power56_r1_2_eq k
  · exact power56_r1_3_eq k
  · exact power56_r1_4_eq k
  · exact power56_r1_5_eq k
  · exact power56_r1_6_eq k
  · exact power56_r1_7_eq k
  · exact power56_r1_8_eq k
  · exact power56_r1_9_eq k
  · exact power56_r1_10_eq k
  · exact power56_r1_11_eq k
  · exact power56_r1_12_eq k
  · exact power56_r1_13_eq k
  · exact power56_r1_14_eq k
  · exact power56_r1_15_eq k
lemma power56_r2_0_eq : ∀ k : Fin 16, power56Expr 2 0 k = power56_r2_0 k := by decide +kernel
lemma power56_r2_1_eq : ∀ k : Fin 16, power56Expr 2 1 k = power56_r2_1 k := by decide +kernel
lemma power56_r2_2_eq : ∀ k : Fin 16, power56Expr 2 2 k = power56_r2_2 k := by decide +kernel
lemma power56_r2_3_eq : ∀ k : Fin 16, power56Expr 2 3 k = power56_r2_3 k := by decide +kernel
lemma power56_r2_4_eq : ∀ k : Fin 16, power56Expr 2 4 k = power56_r2_4 k := by decide +kernel
lemma power56_r2_5_eq : ∀ k : Fin 16, power56Expr 2 5 k = power56_r2_5 k := by decide +kernel
lemma power56_r2_6_eq : ∀ k : Fin 16, power56Expr 2 6 k = power56_r2_6 k := by decide +kernel
lemma power56_r2_7_eq : ∀ k : Fin 16, power56Expr 2 7 k = power56_r2_7 k := by decide +kernel
lemma power56_r2_8_eq : ∀ k : Fin 16, power56Expr 2 8 k = power56_r2_8 k := by decide +kernel
lemma power56_r2_9_eq : ∀ k : Fin 16, power56Expr 2 9 k = power56_r2_9 k := by decide +kernel
lemma power56_r2_10_eq : ∀ k : Fin 16, power56Expr 2 10 k = power56_r2_10 k := by decide +kernel
lemma power56_r2_11_eq : ∀ k : Fin 16, power56Expr 2 11 k = power56_r2_11 k := by decide +kernel
lemma power56_r2_12_eq : ∀ k : Fin 16, power56Expr 2 12 k = power56_r2_12 k := by decide +kernel
lemma power56_r2_13_eq : ∀ k : Fin 16, power56Expr 2 13 k = power56_r2_13 k := by decide +kernel
lemma power56_r2_14_eq : ∀ k : Fin 16, power56Expr 2 14 k = power56_r2_14 k := by decide +kernel
lemma power56_r2_15_eq : ∀ k : Fin 16, power56Expr 2 15 k = power56_r2_15 k := by decide +kernel
lemma power56_r2_eq (i k : Fin 16) : power56Expr 2 i k = power56_r2 i k := by
  fin_cases i
  · exact power56_r2_0_eq k
  · exact power56_r2_1_eq k
  · exact power56_r2_2_eq k
  · exact power56_r2_3_eq k
  · exact power56_r2_4_eq k
  · exact power56_r2_5_eq k
  · exact power56_r2_6_eq k
  · exact power56_r2_7_eq k
  · exact power56_r2_8_eq k
  · exact power56_r2_9_eq k
  · exact power56_r2_10_eq k
  · exact power56_r2_11_eq k
  · exact power56_r2_12_eq k
  · exact power56_r2_13_eq k
  · exact power56_r2_14_eq k
  · exact power56_r2_15_eq k
lemma power56_r3_0_eq : ∀ k : Fin 16, power56Expr 3 0 k = power56_r3_0 k := by decide +kernel
lemma power56_r3_1_eq : ∀ k : Fin 16, power56Expr 3 1 k = power56_r3_1 k := by decide +kernel
lemma power56_r3_2_eq : ∀ k : Fin 16, power56Expr 3 2 k = power56_r3_2 k := by decide +kernel
lemma power56_r3_3_eq : ∀ k : Fin 16, power56Expr 3 3 k = power56_r3_3 k := by decide +kernel
lemma power56_r3_4_eq : ∀ k : Fin 16, power56Expr 3 4 k = power56_r3_4 k := by decide +kernel
lemma power56_r3_5_eq : ∀ k : Fin 16, power56Expr 3 5 k = power56_r3_5 k := by decide +kernel
lemma power56_r3_6_eq : ∀ k : Fin 16, power56Expr 3 6 k = power56_r3_6 k := by decide +kernel
lemma power56_r3_7_eq : ∀ k : Fin 16, power56Expr 3 7 k = power56_r3_7 k := by decide +kernel
lemma power56_r3_8_eq : ∀ k : Fin 16, power56Expr 3 8 k = power56_r3_8 k := by decide +kernel
lemma power56_r3_9_eq : ∀ k : Fin 16, power56Expr 3 9 k = power56_r3_9 k := by decide +kernel
lemma power56_r3_10_eq : ∀ k : Fin 16, power56Expr 3 10 k = power56_r3_10 k := by decide +kernel
lemma power56_r3_11_eq : ∀ k : Fin 16, power56Expr 3 11 k = power56_r3_11 k := by decide +kernel
lemma power56_r3_12_eq : ∀ k : Fin 16, power56Expr 3 12 k = power56_r3_12 k := by decide +kernel
lemma power56_r3_13_eq : ∀ k : Fin 16, power56Expr 3 13 k = power56_r3_13 k := by decide +kernel
lemma power56_r3_14_eq : ∀ k : Fin 16, power56Expr 3 14 k = power56_r3_14 k := by decide +kernel
lemma power56_r3_15_eq : ∀ k : Fin 16, power56Expr 3 15 k = power56_r3_15 k := by decide +kernel
lemma power56_r3_eq (i k : Fin 16) : power56Expr 3 i k = power56_r3 i k := by
  fin_cases i
  · exact power56_r3_0_eq k
  · exact power56_r3_1_eq k
  · exact power56_r3_2_eq k
  · exact power56_r3_3_eq k
  · exact power56_r3_4_eq k
  · exact power56_r3_5_eq k
  · exact power56_r3_6_eq k
  · exact power56_r3_7_eq k
  · exact power56_r3_8_eq k
  · exact power56_r3_9_eq k
  · exact power56_r3_10_eq k
  · exact power56_r3_11_eq k
  · exact power56_r3_12_eq k
  · exact power56_r3_13_eq k
  · exact power56_r3_14_eq k
  · exact power56_r3_15_eq k
lemma power56_r4_0_eq : ∀ k : Fin 16, power56Expr 4 0 k = power56_r4_0 k := by decide +kernel
lemma power56_r4_1_eq : ∀ k : Fin 16, power56Expr 4 1 k = power56_r4_1 k := by decide +kernel
lemma power56_r4_2_eq : ∀ k : Fin 16, power56Expr 4 2 k = power56_r4_2 k := by decide +kernel
lemma power56_r4_3_eq : ∀ k : Fin 16, power56Expr 4 3 k = power56_r4_3 k := by decide +kernel
lemma power56_r4_4_eq : ∀ k : Fin 16, power56Expr 4 4 k = power56_r4_4 k := by decide +kernel
lemma power56_r4_5_eq : ∀ k : Fin 16, power56Expr 4 5 k = power56_r4_5 k := by decide +kernel
lemma power56_r4_6_eq : ∀ k : Fin 16, power56Expr 4 6 k = power56_r4_6 k := by decide +kernel
lemma power56_r4_7_eq : ∀ k : Fin 16, power56Expr 4 7 k = power56_r4_7 k := by decide +kernel
lemma power56_r4_8_eq : ∀ k : Fin 16, power56Expr 4 8 k = power56_r4_8 k := by decide +kernel
lemma power56_r4_9_eq : ∀ k : Fin 16, power56Expr 4 9 k = power56_r4_9 k := by decide +kernel
lemma power56_r4_10_eq : ∀ k : Fin 16, power56Expr 4 10 k = power56_r4_10 k := by decide +kernel
lemma power56_r4_11_eq : ∀ k : Fin 16, power56Expr 4 11 k = power56_r4_11 k := by decide +kernel
lemma power56_r4_12_eq : ∀ k : Fin 16, power56Expr 4 12 k = power56_r4_12 k := by decide +kernel
lemma power56_r4_13_eq : ∀ k : Fin 16, power56Expr 4 13 k = power56_r4_13 k := by decide +kernel
lemma power56_r4_14_eq : ∀ k : Fin 16, power56Expr 4 14 k = power56_r4_14 k := by decide +kernel
lemma power56_r4_15_eq : ∀ k : Fin 16, power56Expr 4 15 k = power56_r4_15 k := by decide +kernel
lemma power56_r4_eq (i k : Fin 16) : power56Expr 4 i k = power56_r4 i k := by
  fin_cases i
  · exact power56_r4_0_eq k
  · exact power56_r4_1_eq k
  · exact power56_r4_2_eq k
  · exact power56_r4_3_eq k
  · exact power56_r4_4_eq k
  · exact power56_r4_5_eq k
  · exact power56_r4_6_eq k
  · exact power56_r4_7_eq k
  · exact power56_r4_8_eq k
  · exact power56_r4_9_eq k
  · exact power56_r4_10_eq k
  · exact power56_r4_11_eq k
  · exact power56_r4_12_eq k
  · exact power56_r4_13_eq k
  · exact power56_r4_14_eq k
  · exact power56_r4_15_eq k
lemma power56_r5_0_eq : ∀ k : Fin 16, power56Expr 5 0 k = power56_r5_0 k := by decide +kernel
lemma power56_r5_1_eq : ∀ k : Fin 16, power56Expr 5 1 k = power56_r5_1 k := by decide +kernel
lemma power56_r5_2_eq : ∀ k : Fin 16, power56Expr 5 2 k = power56_r5_2 k := by decide +kernel
lemma power56_r5_3_eq : ∀ k : Fin 16, power56Expr 5 3 k = power56_r5_3 k := by decide +kernel
lemma power56_r5_4_eq : ∀ k : Fin 16, power56Expr 5 4 k = power56_r5_4 k := by decide +kernel
lemma power56_r5_5_eq : ∀ k : Fin 16, power56Expr 5 5 k = power56_r5_5 k := by decide +kernel
lemma power56_r5_6_eq : ∀ k : Fin 16, power56Expr 5 6 k = power56_r5_6 k := by decide +kernel
lemma power56_r5_7_eq : ∀ k : Fin 16, power56Expr 5 7 k = power56_r5_7 k := by decide +kernel
lemma power56_r5_8_eq : ∀ k : Fin 16, power56Expr 5 8 k = power56_r5_8 k := by decide +kernel
lemma power56_r5_9_eq : ∀ k : Fin 16, power56Expr 5 9 k = power56_r5_9 k := by decide +kernel
lemma power56_r5_10_eq : ∀ k : Fin 16, power56Expr 5 10 k = power56_r5_10 k := by decide +kernel
lemma power56_r5_11_eq : ∀ k : Fin 16, power56Expr 5 11 k = power56_r5_11 k := by decide +kernel
lemma power56_r5_12_eq : ∀ k : Fin 16, power56Expr 5 12 k = power56_r5_12 k := by decide +kernel
lemma power56_r5_13_eq : ∀ k : Fin 16, power56Expr 5 13 k = power56_r5_13 k := by decide +kernel
lemma power56_r5_14_eq : ∀ k : Fin 16, power56Expr 5 14 k = power56_r5_14 k := by decide +kernel
lemma power56_r5_15_eq : ∀ k : Fin 16, power56Expr 5 15 k = power56_r5_15 k := by decide +kernel
lemma power56_r5_eq (i k : Fin 16) : power56Expr 5 i k = power56_r5 i k := by
  fin_cases i
  · exact power56_r5_0_eq k
  · exact power56_r5_1_eq k
  · exact power56_r5_2_eq k
  · exact power56_r5_3_eq k
  · exact power56_r5_4_eq k
  · exact power56_r5_5_eq k
  · exact power56_r5_6_eq k
  · exact power56_r5_7_eq k
  · exact power56_r5_8_eq k
  · exact power56_r5_9_eq k
  · exact power56_r5_10_eq k
  · exact power56_r5_11_eq k
  · exact power56_r5_12_eq k
  · exact power56_r5_13_eq k
  · exact power56_r5_14_eq k
  · exact power56_r5_15_eq k
lemma power56_eq (j : Fin 6) (i k : Fin 16) : power56Expr j i k = power56 j i k := by
  fin_cases j
  · exact power56_r0_eq i k
  · exact power56_r1_eq i k
  · exact power56_r2_eq i k
  · exact power56_r3_eq i k
  · exact power56_r4_eq i k
  · exact power56_r5_eq i k
lemma power56_contains (j : Fin 6) (i k : Fin 16) :
    (power56 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(56:ℕ))) := by
  rw [← power56_eq]
  unfold power56Expr
  convert exp_direct_step_g (power55_contains j i k) (gridRows_contains_g j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power57_r0_0_eq : ∀ k : Fin 16, power57Expr 0 0 k = power57_r0_0 k := by decide +kernel
lemma power57_r0_1_eq : ∀ k : Fin 16, power57Expr 0 1 k = power57_r0_1 k := by decide +kernel
lemma power57_r0_2_eq : ∀ k : Fin 16, power57Expr 0 2 k = power57_r0_2 k := by decide +kernel
lemma power57_r0_3_eq : ∀ k : Fin 16, power57Expr 0 3 k = power57_r0_3 k := by decide +kernel
lemma power57_r0_4_eq : ∀ k : Fin 16, power57Expr 0 4 k = power57_r0_4 k := by decide +kernel
lemma power57_r0_5_eq : ∀ k : Fin 16, power57Expr 0 5 k = power57_r0_5 k := by decide +kernel
lemma power57_r0_6_eq : ∀ k : Fin 16, power57Expr 0 6 k = power57_r0_6 k := by decide +kernel
lemma power57_r0_7_eq : ∀ k : Fin 16, power57Expr 0 7 k = power57_r0_7 k := by decide +kernel
lemma power57_r0_8_eq : ∀ k : Fin 16, power57Expr 0 8 k = power57_r0_8 k := by decide +kernel
lemma power57_r0_9_eq : ∀ k : Fin 16, power57Expr 0 9 k = power57_r0_9 k := by decide +kernel
lemma power57_r0_10_eq : ∀ k : Fin 16, power57Expr 0 10 k = power57_r0_10 k := by decide +kernel
lemma power57_r0_11_eq : ∀ k : Fin 16, power57Expr 0 11 k = power57_r0_11 k := by decide +kernel
lemma power57_r0_12_eq : ∀ k : Fin 16, power57Expr 0 12 k = power57_r0_12 k := by decide +kernel
lemma power57_r0_13_eq : ∀ k : Fin 16, power57Expr 0 13 k = power57_r0_13 k := by decide +kernel
lemma power57_r0_14_eq : ∀ k : Fin 16, power57Expr 0 14 k = power57_r0_14 k := by decide +kernel
lemma power57_r0_15_eq : ∀ k : Fin 16, power57Expr 0 15 k = power57_r0_15 k := by decide +kernel
lemma power57_r0_eq (i k : Fin 16) : power57Expr 0 i k = power57_r0 i k := by
  fin_cases i
  · exact power57_r0_0_eq k
  · exact power57_r0_1_eq k
  · exact power57_r0_2_eq k
  · exact power57_r0_3_eq k
  · exact power57_r0_4_eq k
  · exact power57_r0_5_eq k
  · exact power57_r0_6_eq k
  · exact power57_r0_7_eq k
  · exact power57_r0_8_eq k
  · exact power57_r0_9_eq k
  · exact power57_r0_10_eq k
  · exact power57_r0_11_eq k
  · exact power57_r0_12_eq k
  · exact power57_r0_13_eq k
  · exact power57_r0_14_eq k
  · exact power57_r0_15_eq k
lemma power57_r1_0_eq : ∀ k : Fin 16, power57Expr 1 0 k = power57_r1_0 k := by decide +kernel
lemma power57_r1_1_eq : ∀ k : Fin 16, power57Expr 1 1 k = power57_r1_1 k := by decide +kernel
lemma power57_r1_2_eq : ∀ k : Fin 16, power57Expr 1 2 k = power57_r1_2 k := by decide +kernel
lemma power57_r1_3_eq : ∀ k : Fin 16, power57Expr 1 3 k = power57_r1_3 k := by decide +kernel
lemma power57_r1_4_eq : ∀ k : Fin 16, power57Expr 1 4 k = power57_r1_4 k := by decide +kernel
lemma power57_r1_5_eq : ∀ k : Fin 16, power57Expr 1 5 k = power57_r1_5 k := by decide +kernel
lemma power57_r1_6_eq : ∀ k : Fin 16, power57Expr 1 6 k = power57_r1_6 k := by decide +kernel
lemma power57_r1_7_eq : ∀ k : Fin 16, power57Expr 1 7 k = power57_r1_7 k := by decide +kernel
lemma power57_r1_8_eq : ∀ k : Fin 16, power57Expr 1 8 k = power57_r1_8 k := by decide +kernel
lemma power57_r1_9_eq : ∀ k : Fin 16, power57Expr 1 9 k = power57_r1_9 k := by decide +kernel
lemma power57_r1_10_eq : ∀ k : Fin 16, power57Expr 1 10 k = power57_r1_10 k := by decide +kernel
lemma power57_r1_11_eq : ∀ k : Fin 16, power57Expr 1 11 k = power57_r1_11 k := by decide +kernel
lemma power57_r1_12_eq : ∀ k : Fin 16, power57Expr 1 12 k = power57_r1_12 k := by decide +kernel
lemma power57_r1_13_eq : ∀ k : Fin 16, power57Expr 1 13 k = power57_r1_13 k := by decide +kernel
lemma power57_r1_14_eq : ∀ k : Fin 16, power57Expr 1 14 k = power57_r1_14 k := by decide +kernel
lemma power57_r1_15_eq : ∀ k : Fin 16, power57Expr 1 15 k = power57_r1_15 k := by decide +kernel
lemma power57_r1_eq (i k : Fin 16) : power57Expr 1 i k = power57_r1 i k := by
  fin_cases i
  · exact power57_r1_0_eq k
  · exact power57_r1_1_eq k
  · exact power57_r1_2_eq k
  · exact power57_r1_3_eq k
  · exact power57_r1_4_eq k
  · exact power57_r1_5_eq k
  · exact power57_r1_6_eq k
  · exact power57_r1_7_eq k
  · exact power57_r1_8_eq k
  · exact power57_r1_9_eq k
  · exact power57_r1_10_eq k
  · exact power57_r1_11_eq k
  · exact power57_r1_12_eq k
  · exact power57_r1_13_eq k
  · exact power57_r1_14_eq k
  · exact power57_r1_15_eq k
lemma power57_r2_0_eq : ∀ k : Fin 16, power57Expr 2 0 k = power57_r2_0 k := by decide +kernel
lemma power57_r2_1_eq : ∀ k : Fin 16, power57Expr 2 1 k = power57_r2_1 k := by decide +kernel
lemma power57_r2_2_eq : ∀ k : Fin 16, power57Expr 2 2 k = power57_r2_2 k := by decide +kernel
lemma power57_r2_3_eq : ∀ k : Fin 16, power57Expr 2 3 k = power57_r2_3 k := by decide +kernel
lemma power57_r2_4_eq : ∀ k : Fin 16, power57Expr 2 4 k = power57_r2_4 k := by decide +kernel
lemma power57_r2_5_eq : ∀ k : Fin 16, power57Expr 2 5 k = power57_r2_5 k := by decide +kernel
lemma power57_r2_6_eq : ∀ k : Fin 16, power57Expr 2 6 k = power57_r2_6 k := by decide +kernel
lemma power57_r2_7_eq : ∀ k : Fin 16, power57Expr 2 7 k = power57_r2_7 k := by decide +kernel
lemma power57_r2_8_eq : ∀ k : Fin 16, power57Expr 2 8 k = power57_r2_8 k := by decide +kernel
lemma power57_r2_9_eq : ∀ k : Fin 16, power57Expr 2 9 k = power57_r2_9 k := by decide +kernel
lemma power57_r2_10_eq : ∀ k : Fin 16, power57Expr 2 10 k = power57_r2_10 k := by decide +kernel
lemma power57_r2_11_eq : ∀ k : Fin 16, power57Expr 2 11 k = power57_r2_11 k := by decide +kernel
lemma power57_r2_12_eq : ∀ k : Fin 16, power57Expr 2 12 k = power57_r2_12 k := by decide +kernel
lemma power57_r2_13_eq : ∀ k : Fin 16, power57Expr 2 13 k = power57_r2_13 k := by decide +kernel
lemma power57_r2_14_eq : ∀ k : Fin 16, power57Expr 2 14 k = power57_r2_14 k := by decide +kernel
lemma power57_r2_15_eq : ∀ k : Fin 16, power57Expr 2 15 k = power57_r2_15 k := by decide +kernel
lemma power57_r2_eq (i k : Fin 16) : power57Expr 2 i k = power57_r2 i k := by
  fin_cases i
  · exact power57_r2_0_eq k
  · exact power57_r2_1_eq k
  · exact power57_r2_2_eq k
  · exact power57_r2_3_eq k
  · exact power57_r2_4_eq k
  · exact power57_r2_5_eq k
  · exact power57_r2_6_eq k
  · exact power57_r2_7_eq k
  · exact power57_r2_8_eq k
  · exact power57_r2_9_eq k
  · exact power57_r2_10_eq k
  · exact power57_r2_11_eq k
  · exact power57_r2_12_eq k
  · exact power57_r2_13_eq k
  · exact power57_r2_14_eq k
  · exact power57_r2_15_eq k
lemma power57_r3_0_eq : ∀ k : Fin 16, power57Expr 3 0 k = power57_r3_0 k := by decide +kernel
lemma power57_r3_1_eq : ∀ k : Fin 16, power57Expr 3 1 k = power57_r3_1 k := by decide +kernel
lemma power57_r3_2_eq : ∀ k : Fin 16, power57Expr 3 2 k = power57_r3_2 k := by decide +kernel
lemma power57_r3_3_eq : ∀ k : Fin 16, power57Expr 3 3 k = power57_r3_3 k := by decide +kernel
lemma power57_r3_4_eq : ∀ k : Fin 16, power57Expr 3 4 k = power57_r3_4 k := by decide +kernel
lemma power57_r3_5_eq : ∀ k : Fin 16, power57Expr 3 5 k = power57_r3_5 k := by decide +kernel
lemma power57_r3_6_eq : ∀ k : Fin 16, power57Expr 3 6 k = power57_r3_6 k := by decide +kernel
lemma power57_r3_7_eq : ∀ k : Fin 16, power57Expr 3 7 k = power57_r3_7 k := by decide +kernel
lemma power57_r3_8_eq : ∀ k : Fin 16, power57Expr 3 8 k = power57_r3_8 k := by decide +kernel
lemma power57_r3_9_eq : ∀ k : Fin 16, power57Expr 3 9 k = power57_r3_9 k := by decide +kernel
lemma power57_r3_10_eq : ∀ k : Fin 16, power57Expr 3 10 k = power57_r3_10 k := by decide +kernel
lemma power57_r3_11_eq : ∀ k : Fin 16, power57Expr 3 11 k = power57_r3_11 k := by decide +kernel
lemma power57_r3_12_eq : ∀ k : Fin 16, power57Expr 3 12 k = power57_r3_12 k := by decide +kernel
lemma power57_r3_13_eq : ∀ k : Fin 16, power57Expr 3 13 k = power57_r3_13 k := by decide +kernel
lemma power57_r3_14_eq : ∀ k : Fin 16, power57Expr 3 14 k = power57_r3_14 k := by decide +kernel
lemma power57_r3_15_eq : ∀ k : Fin 16, power57Expr 3 15 k = power57_r3_15 k := by decide +kernel
lemma power57_r3_eq (i k : Fin 16) : power57Expr 3 i k = power57_r3 i k := by
  fin_cases i
  · exact power57_r3_0_eq k
  · exact power57_r3_1_eq k
  · exact power57_r3_2_eq k
  · exact power57_r3_3_eq k
  · exact power57_r3_4_eq k
  · exact power57_r3_5_eq k
  · exact power57_r3_6_eq k
  · exact power57_r3_7_eq k
  · exact power57_r3_8_eq k
  · exact power57_r3_9_eq k
  · exact power57_r3_10_eq k
  · exact power57_r3_11_eq k
  · exact power57_r3_12_eq k
  · exact power57_r3_13_eq k
  · exact power57_r3_14_eq k
  · exact power57_r3_15_eq k
lemma power57_r4_0_eq : ∀ k : Fin 16, power57Expr 4 0 k = power57_r4_0 k := by decide +kernel
lemma power57_r4_1_eq : ∀ k : Fin 16, power57Expr 4 1 k = power57_r4_1 k := by decide +kernel
lemma power57_r4_2_eq : ∀ k : Fin 16, power57Expr 4 2 k = power57_r4_2 k := by decide +kernel
lemma power57_r4_3_eq : ∀ k : Fin 16, power57Expr 4 3 k = power57_r4_3 k := by decide +kernel
lemma power57_r4_4_eq : ∀ k : Fin 16, power57Expr 4 4 k = power57_r4_4 k := by decide +kernel
lemma power57_r4_5_eq : ∀ k : Fin 16, power57Expr 4 5 k = power57_r4_5 k := by decide +kernel
lemma power57_r4_6_eq : ∀ k : Fin 16, power57Expr 4 6 k = power57_r4_6 k := by decide +kernel
lemma power57_r4_7_eq : ∀ k : Fin 16, power57Expr 4 7 k = power57_r4_7 k := by decide +kernel
lemma power57_r4_8_eq : ∀ k : Fin 16, power57Expr 4 8 k = power57_r4_8 k := by decide +kernel
lemma power57_r4_9_eq : ∀ k : Fin 16, power57Expr 4 9 k = power57_r4_9 k := by decide +kernel
lemma power57_r4_10_eq : ∀ k : Fin 16, power57Expr 4 10 k = power57_r4_10 k := by decide +kernel
lemma power57_r4_11_eq : ∀ k : Fin 16, power57Expr 4 11 k = power57_r4_11 k := by decide +kernel
lemma power57_r4_12_eq : ∀ k : Fin 16, power57Expr 4 12 k = power57_r4_12 k := by decide +kernel
lemma power57_r4_13_eq : ∀ k : Fin 16, power57Expr 4 13 k = power57_r4_13 k := by decide +kernel
lemma power57_r4_14_eq : ∀ k : Fin 16, power57Expr 4 14 k = power57_r4_14 k := by decide +kernel
lemma power57_r4_15_eq : ∀ k : Fin 16, power57Expr 4 15 k = power57_r4_15 k := by decide +kernel
lemma power57_r4_eq (i k : Fin 16) : power57Expr 4 i k = power57_r4 i k := by
  fin_cases i
  · exact power57_r4_0_eq k
  · exact power57_r4_1_eq k
  · exact power57_r4_2_eq k
  · exact power57_r4_3_eq k
  · exact power57_r4_4_eq k
  · exact power57_r4_5_eq k
  · exact power57_r4_6_eq k
  · exact power57_r4_7_eq k
  · exact power57_r4_8_eq k
  · exact power57_r4_9_eq k
  · exact power57_r4_10_eq k
  · exact power57_r4_11_eq k
  · exact power57_r4_12_eq k
  · exact power57_r4_13_eq k
  · exact power57_r4_14_eq k
  · exact power57_r4_15_eq k
lemma power57_r5_0_eq : ∀ k : Fin 16, power57Expr 5 0 k = power57_r5_0 k := by decide +kernel
lemma power57_r5_1_eq : ∀ k : Fin 16, power57Expr 5 1 k = power57_r5_1 k := by decide +kernel
lemma power57_r5_2_eq : ∀ k : Fin 16, power57Expr 5 2 k = power57_r5_2 k := by decide +kernel
lemma power57_r5_3_eq : ∀ k : Fin 16, power57Expr 5 3 k = power57_r5_3 k := by decide +kernel
lemma power57_r5_4_eq : ∀ k : Fin 16, power57Expr 5 4 k = power57_r5_4 k := by decide +kernel
lemma power57_r5_5_eq : ∀ k : Fin 16, power57Expr 5 5 k = power57_r5_5 k := by decide +kernel
lemma power57_r5_6_eq : ∀ k : Fin 16, power57Expr 5 6 k = power57_r5_6 k := by decide +kernel
lemma power57_r5_7_eq : ∀ k : Fin 16, power57Expr 5 7 k = power57_r5_7 k := by decide +kernel
lemma power57_r5_8_eq : ∀ k : Fin 16, power57Expr 5 8 k = power57_r5_8 k := by decide +kernel
lemma power57_r5_9_eq : ∀ k : Fin 16, power57Expr 5 9 k = power57_r5_9 k := by decide +kernel
lemma power57_r5_10_eq : ∀ k : Fin 16, power57Expr 5 10 k = power57_r5_10 k := by decide +kernel
lemma power57_r5_11_eq : ∀ k : Fin 16, power57Expr 5 11 k = power57_r5_11 k := by decide +kernel
lemma power57_r5_12_eq : ∀ k : Fin 16, power57Expr 5 12 k = power57_r5_12 k := by decide +kernel
lemma power57_r5_13_eq : ∀ k : Fin 16, power57Expr 5 13 k = power57_r5_13 k := by decide +kernel
lemma power57_r5_14_eq : ∀ k : Fin 16, power57Expr 5 14 k = power57_r5_14 k := by decide +kernel
lemma power57_r5_15_eq : ∀ k : Fin 16, power57Expr 5 15 k = power57_r5_15 k := by decide +kernel
lemma power57_r5_eq (i k : Fin 16) : power57Expr 5 i k = power57_r5 i k := by
  fin_cases i
  · exact power57_r5_0_eq k
  · exact power57_r5_1_eq k
  · exact power57_r5_2_eq k
  · exact power57_r5_3_eq k
  · exact power57_r5_4_eq k
  · exact power57_r5_5_eq k
  · exact power57_r5_6_eq k
  · exact power57_r5_7_eq k
  · exact power57_r5_8_eq k
  · exact power57_r5_9_eq k
  · exact power57_r5_10_eq k
  · exact power57_r5_11_eq k
  · exact power57_r5_12_eq k
  · exact power57_r5_13_eq k
  · exact power57_r5_14_eq k
  · exact power57_r5_15_eq k
lemma power57_eq (j : Fin 6) (i k : Fin 16) : power57Expr j i k = power57 j i k := by
  fin_cases j
  · exact power57_r0_eq i k
  · exact power57_r1_eq i k
  · exact power57_r2_eq i k
  · exact power57_r3_eq i k
  · exact power57_r4_eq i k
  · exact power57_r5_eq i k
lemma power57_contains_g_oai (j : Fin 6) (i k : Fin 16) :
    (power57 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(57:ℕ))) := by
  rw [← power57_eq]
  unfold power57Expr
  convert exp_direct_step_g (power56_contains j i k) (gridRows_contains_g j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.power57_contains_g_oai := @OAI.SharpPlanar.CachedData.power57_contains_g_oai
