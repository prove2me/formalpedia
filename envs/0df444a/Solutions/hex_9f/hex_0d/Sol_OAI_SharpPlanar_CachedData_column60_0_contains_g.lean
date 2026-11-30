-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.column60_0_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T09:23:47.192455+00:00
-- url     : https://prove2.me/submissions/e437cd62-ba7d-4960-9ae8-56aeef68d57a

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_30.hex_60.Def_OAIQ098G191
import Definitions.hex_6e.hex_65.Def_OAIQ098G273
import Definitions.hex_c5.hex_03.Def_OAIQ098G332
import Definitions.hex_60.hex_20.Def_OAIQ098G334
import Theorems.hex_f9.hex_11.Thm_OAI_SharpPlanar_CachedData_amp0_0_eq_g
import Theorems.hex_a8.hex_8c.Thm_OAI_SharpPlanar_CachedData_power57_contains_g
import Theorems.hex_f2.hex_f6.Thm_OAI_SharpPlanar_IntegerAlpha_aLookup_contains_g
import Theorems.hex_96.hex_61.Thm_OAI_SharpPlanar_IntegerAlpha_bLookup_contains_g
import Theorems.hex_c9.hex_7a.Thm_OAI_SharpPlanar_IntegerBasis_basisAlpha_mod_g
import Theorems.hex_91.hex_47.Thm_OAI_SharpPlanar_IntegerBasis_basisBeta_mod_g
import Theorems.hex_11.hex_ef.Thm_OAI_SharpPlanar_IntegerBasis_basisFunction_wave_g
import Theorems.hex_95.hex_d8.Thm_OAI_SharpPlanar_IntegerBasis_exp_direct_step_g
import Theorems.hex_ae.hex_fb.Thm_OAI_SharpPlanar_IntegerBasis_waveAmplitudeBox_contains_g
import Theorems.hex_dc.hex_01.Thm_OAI_SharpPlanar_IntegerCompact_weightRows_contains_g
import Theorems.hex_42.hex_df.Thm_OAI_SharpPlanar_IntegerGrid_gridRows_contains_g
import Theorems.hex_c1.hex_84.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_contains_mul_g
import Theorems.hex_8a.hex_74.Thm_OAI_SharpPlanar_IntegerIntervals_rcast_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerBasis
open IntegerIntervals

lemma waveAmplitude_mod (d : Bool) (n j : ℕ) (t : ℝ) :
    waveAmplitude d (n%12) j t = waveAmplitude d n j t := by
  simp only [waveAmplitude,basisAlpha_mod_g,basisBeta_mod_g]

end SharpPlanar.IntegerBasis

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Amplitudes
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
lemma amp0_0_contains (j : Fin 6) (i k : Fin 16) :
    (amp0_0 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*waveAmplitude false 0 j.val (quadraturePoint j.val (16*i.val+k.val))) := by
  rw [← amp0_0_eq_g]
  exact CBox.contains_mul_g (rcast_contains_g (weightRows_contains_g i k))
    (waveAmplitudeBox_contains_g (gridRows_contains_g j i k) (aLookup_contains_g 0 j) (bLookup_contains_g 0 j) false)
end SharpPlanar.CachedData

end OAI
end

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
lemma power58_r0_0_eq : ∀ k : Fin 16, power58Expr 0 0 k = power58_r0_0 k := by decide +kernel
lemma power58_r0_1_eq : ∀ k : Fin 16, power58Expr 0 1 k = power58_r0_1 k := by decide +kernel
lemma power58_r0_2_eq : ∀ k : Fin 16, power58Expr 0 2 k = power58_r0_2 k := by decide +kernel
lemma power58_r0_3_eq : ∀ k : Fin 16, power58Expr 0 3 k = power58_r0_3 k := by decide +kernel
lemma power58_r0_4_eq : ∀ k : Fin 16, power58Expr 0 4 k = power58_r0_4 k := by decide +kernel
lemma power58_r0_5_eq : ∀ k : Fin 16, power58Expr 0 5 k = power58_r0_5 k := by decide +kernel
lemma power58_r0_6_eq : ∀ k : Fin 16, power58Expr 0 6 k = power58_r0_6 k := by decide +kernel
lemma power58_r0_7_eq : ∀ k : Fin 16, power58Expr 0 7 k = power58_r0_7 k := by decide +kernel
lemma power58_r0_8_eq : ∀ k : Fin 16, power58Expr 0 8 k = power58_r0_8 k := by decide +kernel
lemma power58_r0_9_eq : ∀ k : Fin 16, power58Expr 0 9 k = power58_r0_9 k := by decide +kernel
lemma power58_r0_10_eq : ∀ k : Fin 16, power58Expr 0 10 k = power58_r0_10 k := by decide +kernel
lemma power58_r0_11_eq : ∀ k : Fin 16, power58Expr 0 11 k = power58_r0_11 k := by decide +kernel
lemma power58_r0_12_eq : ∀ k : Fin 16, power58Expr 0 12 k = power58_r0_12 k := by decide +kernel
lemma power58_r0_13_eq : ∀ k : Fin 16, power58Expr 0 13 k = power58_r0_13 k := by decide +kernel
lemma power58_r0_14_eq : ∀ k : Fin 16, power58Expr 0 14 k = power58_r0_14 k := by decide +kernel
lemma power58_r0_15_eq : ∀ k : Fin 16, power58Expr 0 15 k = power58_r0_15 k := by decide +kernel
lemma power58_r0_eq (i k : Fin 16) : power58Expr 0 i k = power58_r0 i k := by
  fin_cases i
  · exact power58_r0_0_eq k
  · exact power58_r0_1_eq k
  · exact power58_r0_2_eq k
  · exact power58_r0_3_eq k
  · exact power58_r0_4_eq k
  · exact power58_r0_5_eq k
  · exact power58_r0_6_eq k
  · exact power58_r0_7_eq k
  · exact power58_r0_8_eq k
  · exact power58_r0_9_eq k
  · exact power58_r0_10_eq k
  · exact power58_r0_11_eq k
  · exact power58_r0_12_eq k
  · exact power58_r0_13_eq k
  · exact power58_r0_14_eq k
  · exact power58_r0_15_eq k
lemma power58_r1_0_eq : ∀ k : Fin 16, power58Expr 1 0 k = power58_r1_0 k := by decide +kernel
lemma power58_r1_1_eq : ∀ k : Fin 16, power58Expr 1 1 k = power58_r1_1 k := by decide +kernel
lemma power58_r1_2_eq : ∀ k : Fin 16, power58Expr 1 2 k = power58_r1_2 k := by decide +kernel
lemma power58_r1_3_eq : ∀ k : Fin 16, power58Expr 1 3 k = power58_r1_3 k := by decide +kernel
lemma power58_r1_4_eq : ∀ k : Fin 16, power58Expr 1 4 k = power58_r1_4 k := by decide +kernel
lemma power58_r1_5_eq : ∀ k : Fin 16, power58Expr 1 5 k = power58_r1_5 k := by decide +kernel
lemma power58_r1_6_eq : ∀ k : Fin 16, power58Expr 1 6 k = power58_r1_6 k := by decide +kernel
lemma power58_r1_7_eq : ∀ k : Fin 16, power58Expr 1 7 k = power58_r1_7 k := by decide +kernel
lemma power58_r1_8_eq : ∀ k : Fin 16, power58Expr 1 8 k = power58_r1_8 k := by decide +kernel
lemma power58_r1_9_eq : ∀ k : Fin 16, power58Expr 1 9 k = power58_r1_9 k := by decide +kernel
lemma power58_r1_10_eq : ∀ k : Fin 16, power58Expr 1 10 k = power58_r1_10 k := by decide +kernel
lemma power58_r1_11_eq : ∀ k : Fin 16, power58Expr 1 11 k = power58_r1_11 k := by decide +kernel
lemma power58_r1_12_eq : ∀ k : Fin 16, power58Expr 1 12 k = power58_r1_12 k := by decide +kernel
lemma power58_r1_13_eq : ∀ k : Fin 16, power58Expr 1 13 k = power58_r1_13 k := by decide +kernel
lemma power58_r1_14_eq : ∀ k : Fin 16, power58Expr 1 14 k = power58_r1_14 k := by decide +kernel
lemma power58_r1_15_eq : ∀ k : Fin 16, power58Expr 1 15 k = power58_r1_15 k := by decide +kernel
lemma power58_r1_eq (i k : Fin 16) : power58Expr 1 i k = power58_r1 i k := by
  fin_cases i
  · exact power58_r1_0_eq k
  · exact power58_r1_1_eq k
  · exact power58_r1_2_eq k
  · exact power58_r1_3_eq k
  · exact power58_r1_4_eq k
  · exact power58_r1_5_eq k
  · exact power58_r1_6_eq k
  · exact power58_r1_7_eq k
  · exact power58_r1_8_eq k
  · exact power58_r1_9_eq k
  · exact power58_r1_10_eq k
  · exact power58_r1_11_eq k
  · exact power58_r1_12_eq k
  · exact power58_r1_13_eq k
  · exact power58_r1_14_eq k
  · exact power58_r1_15_eq k
lemma power58_r2_0_eq : ∀ k : Fin 16, power58Expr 2 0 k = power58_r2_0 k := by decide +kernel
lemma power58_r2_1_eq : ∀ k : Fin 16, power58Expr 2 1 k = power58_r2_1 k := by decide +kernel
lemma power58_r2_2_eq : ∀ k : Fin 16, power58Expr 2 2 k = power58_r2_2 k := by decide +kernel
lemma power58_r2_3_eq : ∀ k : Fin 16, power58Expr 2 3 k = power58_r2_3 k := by decide +kernel
lemma power58_r2_4_eq : ∀ k : Fin 16, power58Expr 2 4 k = power58_r2_4 k := by decide +kernel
lemma power58_r2_5_eq : ∀ k : Fin 16, power58Expr 2 5 k = power58_r2_5 k := by decide +kernel
lemma power58_r2_6_eq : ∀ k : Fin 16, power58Expr 2 6 k = power58_r2_6 k := by decide +kernel
lemma power58_r2_7_eq : ∀ k : Fin 16, power58Expr 2 7 k = power58_r2_7 k := by decide +kernel
lemma power58_r2_8_eq : ∀ k : Fin 16, power58Expr 2 8 k = power58_r2_8 k := by decide +kernel
lemma power58_r2_9_eq : ∀ k : Fin 16, power58Expr 2 9 k = power58_r2_9 k := by decide +kernel
lemma power58_r2_10_eq : ∀ k : Fin 16, power58Expr 2 10 k = power58_r2_10 k := by decide +kernel
lemma power58_r2_11_eq : ∀ k : Fin 16, power58Expr 2 11 k = power58_r2_11 k := by decide +kernel
lemma power58_r2_12_eq : ∀ k : Fin 16, power58Expr 2 12 k = power58_r2_12 k := by decide +kernel
lemma power58_r2_13_eq : ∀ k : Fin 16, power58Expr 2 13 k = power58_r2_13 k := by decide +kernel
lemma power58_r2_14_eq : ∀ k : Fin 16, power58Expr 2 14 k = power58_r2_14 k := by decide +kernel
lemma power58_r2_15_eq : ∀ k : Fin 16, power58Expr 2 15 k = power58_r2_15 k := by decide +kernel
lemma power58_r2_eq (i k : Fin 16) : power58Expr 2 i k = power58_r2 i k := by
  fin_cases i
  · exact power58_r2_0_eq k
  · exact power58_r2_1_eq k
  · exact power58_r2_2_eq k
  · exact power58_r2_3_eq k
  · exact power58_r2_4_eq k
  · exact power58_r2_5_eq k
  · exact power58_r2_6_eq k
  · exact power58_r2_7_eq k
  · exact power58_r2_8_eq k
  · exact power58_r2_9_eq k
  · exact power58_r2_10_eq k
  · exact power58_r2_11_eq k
  · exact power58_r2_12_eq k
  · exact power58_r2_13_eq k
  · exact power58_r2_14_eq k
  · exact power58_r2_15_eq k
lemma power58_r3_0_eq : ∀ k : Fin 16, power58Expr 3 0 k = power58_r3_0 k := by decide +kernel
lemma power58_r3_1_eq : ∀ k : Fin 16, power58Expr 3 1 k = power58_r3_1 k := by decide +kernel
lemma power58_r3_2_eq : ∀ k : Fin 16, power58Expr 3 2 k = power58_r3_2 k := by decide +kernel
lemma power58_r3_3_eq : ∀ k : Fin 16, power58Expr 3 3 k = power58_r3_3 k := by decide +kernel
lemma power58_r3_4_eq : ∀ k : Fin 16, power58Expr 3 4 k = power58_r3_4 k := by decide +kernel
lemma power58_r3_5_eq : ∀ k : Fin 16, power58Expr 3 5 k = power58_r3_5 k := by decide +kernel
lemma power58_r3_6_eq : ∀ k : Fin 16, power58Expr 3 6 k = power58_r3_6 k := by decide +kernel
lemma power58_r3_7_eq : ∀ k : Fin 16, power58Expr 3 7 k = power58_r3_7 k := by decide +kernel
lemma power58_r3_8_eq : ∀ k : Fin 16, power58Expr 3 8 k = power58_r3_8 k := by decide +kernel
lemma power58_r3_9_eq : ∀ k : Fin 16, power58Expr 3 9 k = power58_r3_9 k := by decide +kernel
lemma power58_r3_10_eq : ∀ k : Fin 16, power58Expr 3 10 k = power58_r3_10 k := by decide +kernel
lemma power58_r3_11_eq : ∀ k : Fin 16, power58Expr 3 11 k = power58_r3_11 k := by decide +kernel
lemma power58_r3_12_eq : ∀ k : Fin 16, power58Expr 3 12 k = power58_r3_12 k := by decide +kernel
lemma power58_r3_13_eq : ∀ k : Fin 16, power58Expr 3 13 k = power58_r3_13 k := by decide +kernel
lemma power58_r3_14_eq : ∀ k : Fin 16, power58Expr 3 14 k = power58_r3_14 k := by decide +kernel
lemma power58_r3_15_eq : ∀ k : Fin 16, power58Expr 3 15 k = power58_r3_15 k := by decide +kernel
lemma power58_r3_eq (i k : Fin 16) : power58Expr 3 i k = power58_r3 i k := by
  fin_cases i
  · exact power58_r3_0_eq k
  · exact power58_r3_1_eq k
  · exact power58_r3_2_eq k
  · exact power58_r3_3_eq k
  · exact power58_r3_4_eq k
  · exact power58_r3_5_eq k
  · exact power58_r3_6_eq k
  · exact power58_r3_7_eq k
  · exact power58_r3_8_eq k
  · exact power58_r3_9_eq k
  · exact power58_r3_10_eq k
  · exact power58_r3_11_eq k
  · exact power58_r3_12_eq k
  · exact power58_r3_13_eq k
  · exact power58_r3_14_eq k
  · exact power58_r3_15_eq k
lemma power58_r4_0_eq : ∀ k : Fin 16, power58Expr 4 0 k = power58_r4_0 k := by decide +kernel
lemma power58_r4_1_eq : ∀ k : Fin 16, power58Expr 4 1 k = power58_r4_1 k := by decide +kernel
lemma power58_r4_2_eq : ∀ k : Fin 16, power58Expr 4 2 k = power58_r4_2 k := by decide +kernel
lemma power58_r4_3_eq : ∀ k : Fin 16, power58Expr 4 3 k = power58_r4_3 k := by decide +kernel
lemma power58_r4_4_eq : ∀ k : Fin 16, power58Expr 4 4 k = power58_r4_4 k := by decide +kernel
lemma power58_r4_5_eq : ∀ k : Fin 16, power58Expr 4 5 k = power58_r4_5 k := by decide +kernel
lemma power58_r4_6_eq : ∀ k : Fin 16, power58Expr 4 6 k = power58_r4_6 k := by decide +kernel
lemma power58_r4_7_eq : ∀ k : Fin 16, power58Expr 4 7 k = power58_r4_7 k := by decide +kernel
lemma power58_r4_8_eq : ∀ k : Fin 16, power58Expr 4 8 k = power58_r4_8 k := by decide +kernel
lemma power58_r4_9_eq : ∀ k : Fin 16, power58Expr 4 9 k = power58_r4_9 k := by decide +kernel
lemma power58_r4_10_eq : ∀ k : Fin 16, power58Expr 4 10 k = power58_r4_10 k := by decide +kernel
lemma power58_r4_11_eq : ∀ k : Fin 16, power58Expr 4 11 k = power58_r4_11 k := by decide +kernel
lemma power58_r4_12_eq : ∀ k : Fin 16, power58Expr 4 12 k = power58_r4_12 k := by decide +kernel
lemma power58_r4_13_eq : ∀ k : Fin 16, power58Expr 4 13 k = power58_r4_13 k := by decide +kernel
lemma power58_r4_14_eq : ∀ k : Fin 16, power58Expr 4 14 k = power58_r4_14 k := by decide +kernel
lemma power58_r4_15_eq : ∀ k : Fin 16, power58Expr 4 15 k = power58_r4_15 k := by decide +kernel
lemma power58_r4_eq (i k : Fin 16) : power58Expr 4 i k = power58_r4 i k := by
  fin_cases i
  · exact power58_r4_0_eq k
  · exact power58_r4_1_eq k
  · exact power58_r4_2_eq k
  · exact power58_r4_3_eq k
  · exact power58_r4_4_eq k
  · exact power58_r4_5_eq k
  · exact power58_r4_6_eq k
  · exact power58_r4_7_eq k
  · exact power58_r4_8_eq k
  · exact power58_r4_9_eq k
  · exact power58_r4_10_eq k
  · exact power58_r4_11_eq k
  · exact power58_r4_12_eq k
  · exact power58_r4_13_eq k
  · exact power58_r4_14_eq k
  · exact power58_r4_15_eq k
lemma power58_r5_0_eq : ∀ k : Fin 16, power58Expr 5 0 k = power58_r5_0 k := by decide +kernel
lemma power58_r5_1_eq : ∀ k : Fin 16, power58Expr 5 1 k = power58_r5_1 k := by decide +kernel
lemma power58_r5_2_eq : ∀ k : Fin 16, power58Expr 5 2 k = power58_r5_2 k := by decide +kernel
lemma power58_r5_3_eq : ∀ k : Fin 16, power58Expr 5 3 k = power58_r5_3 k := by decide +kernel
lemma power58_r5_4_eq : ∀ k : Fin 16, power58Expr 5 4 k = power58_r5_4 k := by decide +kernel
lemma power58_r5_5_eq : ∀ k : Fin 16, power58Expr 5 5 k = power58_r5_5 k := by decide +kernel
lemma power58_r5_6_eq : ∀ k : Fin 16, power58Expr 5 6 k = power58_r5_6 k := by decide +kernel
lemma power58_r5_7_eq : ∀ k : Fin 16, power58Expr 5 7 k = power58_r5_7 k := by decide +kernel
lemma power58_r5_8_eq : ∀ k : Fin 16, power58Expr 5 8 k = power58_r5_8 k := by decide +kernel
lemma power58_r5_9_eq : ∀ k : Fin 16, power58Expr 5 9 k = power58_r5_9 k := by decide +kernel
lemma power58_r5_10_eq : ∀ k : Fin 16, power58Expr 5 10 k = power58_r5_10 k := by decide +kernel
lemma power58_r5_11_eq : ∀ k : Fin 16, power58Expr 5 11 k = power58_r5_11 k := by decide +kernel
lemma power58_r5_12_eq : ∀ k : Fin 16, power58Expr 5 12 k = power58_r5_12 k := by decide +kernel
lemma power58_r5_13_eq : ∀ k : Fin 16, power58Expr 5 13 k = power58_r5_13 k := by decide +kernel
lemma power58_r5_14_eq : ∀ k : Fin 16, power58Expr 5 14 k = power58_r5_14 k := by decide +kernel
lemma power58_r5_15_eq : ∀ k : Fin 16, power58Expr 5 15 k = power58_r5_15 k := by decide +kernel
lemma power58_r5_eq (i k : Fin 16) : power58Expr 5 i k = power58_r5 i k := by
  fin_cases i
  · exact power58_r5_0_eq k
  · exact power58_r5_1_eq k
  · exact power58_r5_2_eq k
  · exact power58_r5_3_eq k
  · exact power58_r5_4_eq k
  · exact power58_r5_5_eq k
  · exact power58_r5_6_eq k
  · exact power58_r5_7_eq k
  · exact power58_r5_8_eq k
  · exact power58_r5_9_eq k
  · exact power58_r5_10_eq k
  · exact power58_r5_11_eq k
  · exact power58_r5_12_eq k
  · exact power58_r5_13_eq k
  · exact power58_r5_14_eq k
  · exact power58_r5_15_eq k
lemma power58_eq (j : Fin 6) (i k : Fin 16) : power58Expr j i k = power58 j i k := by
  fin_cases j
  · exact power58_r0_eq i k
  · exact power58_r1_eq i k
  · exact power58_r2_eq i k
  · exact power58_r3_eq i k
  · exact power58_r4_eq i k
  · exact power58_r5_eq i k
lemma power58_contains (j : Fin 6) (i k : Fin 16) :
    (power58 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(58:ℕ))) := by
  rw [← power58_eq]
  unfold power58Expr
  convert exp_direct_step_g (power57_contains_g j i k) (gridRows_contains_g j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power59_r0_0_eq : ∀ k : Fin 16, power59Expr 0 0 k = power59_r0_0 k := by decide +kernel
lemma power59_r0_1_eq : ∀ k : Fin 16, power59Expr 0 1 k = power59_r0_1 k := by decide +kernel
lemma power59_r0_2_eq : ∀ k : Fin 16, power59Expr 0 2 k = power59_r0_2 k := by decide +kernel
lemma power59_r0_3_eq : ∀ k : Fin 16, power59Expr 0 3 k = power59_r0_3 k := by decide +kernel
lemma power59_r0_4_eq : ∀ k : Fin 16, power59Expr 0 4 k = power59_r0_4 k := by decide +kernel
lemma power59_r0_5_eq : ∀ k : Fin 16, power59Expr 0 5 k = power59_r0_5 k := by decide +kernel
lemma power59_r0_6_eq : ∀ k : Fin 16, power59Expr 0 6 k = power59_r0_6 k := by decide +kernel
lemma power59_r0_7_eq : ∀ k : Fin 16, power59Expr 0 7 k = power59_r0_7 k := by decide +kernel
lemma power59_r0_8_eq : ∀ k : Fin 16, power59Expr 0 8 k = power59_r0_8 k := by decide +kernel
lemma power59_r0_9_eq : ∀ k : Fin 16, power59Expr 0 9 k = power59_r0_9 k := by decide +kernel
lemma power59_r0_10_eq : ∀ k : Fin 16, power59Expr 0 10 k = power59_r0_10 k := by decide +kernel
lemma power59_r0_11_eq : ∀ k : Fin 16, power59Expr 0 11 k = power59_r0_11 k := by decide +kernel
lemma power59_r0_12_eq : ∀ k : Fin 16, power59Expr 0 12 k = power59_r0_12 k := by decide +kernel
lemma power59_r0_13_eq : ∀ k : Fin 16, power59Expr 0 13 k = power59_r0_13 k := by decide +kernel
lemma power59_r0_14_eq : ∀ k : Fin 16, power59Expr 0 14 k = power59_r0_14 k := by decide +kernel
lemma power59_r0_15_eq : ∀ k : Fin 16, power59Expr 0 15 k = power59_r0_15 k := by decide +kernel
lemma power59_r0_eq (i k : Fin 16) : power59Expr 0 i k = power59_r0 i k := by
  fin_cases i
  · exact power59_r0_0_eq k
  · exact power59_r0_1_eq k
  · exact power59_r0_2_eq k
  · exact power59_r0_3_eq k
  · exact power59_r0_4_eq k
  · exact power59_r0_5_eq k
  · exact power59_r0_6_eq k
  · exact power59_r0_7_eq k
  · exact power59_r0_8_eq k
  · exact power59_r0_9_eq k
  · exact power59_r0_10_eq k
  · exact power59_r0_11_eq k
  · exact power59_r0_12_eq k
  · exact power59_r0_13_eq k
  · exact power59_r0_14_eq k
  · exact power59_r0_15_eq k
lemma power59_r1_0_eq : ∀ k : Fin 16, power59Expr 1 0 k = power59_r1_0 k := by decide +kernel
lemma power59_r1_1_eq : ∀ k : Fin 16, power59Expr 1 1 k = power59_r1_1 k := by decide +kernel
lemma power59_r1_2_eq : ∀ k : Fin 16, power59Expr 1 2 k = power59_r1_2 k := by decide +kernel
lemma power59_r1_3_eq : ∀ k : Fin 16, power59Expr 1 3 k = power59_r1_3 k := by decide +kernel
lemma power59_r1_4_eq : ∀ k : Fin 16, power59Expr 1 4 k = power59_r1_4 k := by decide +kernel
lemma power59_r1_5_eq : ∀ k : Fin 16, power59Expr 1 5 k = power59_r1_5 k := by decide +kernel
lemma power59_r1_6_eq : ∀ k : Fin 16, power59Expr 1 6 k = power59_r1_6 k := by decide +kernel
lemma power59_r1_7_eq : ∀ k : Fin 16, power59Expr 1 7 k = power59_r1_7 k := by decide +kernel
lemma power59_r1_8_eq : ∀ k : Fin 16, power59Expr 1 8 k = power59_r1_8 k := by decide +kernel
lemma power59_r1_9_eq : ∀ k : Fin 16, power59Expr 1 9 k = power59_r1_9 k := by decide +kernel
lemma power59_r1_10_eq : ∀ k : Fin 16, power59Expr 1 10 k = power59_r1_10 k := by decide +kernel
lemma power59_r1_11_eq : ∀ k : Fin 16, power59Expr 1 11 k = power59_r1_11 k := by decide +kernel
lemma power59_r1_12_eq : ∀ k : Fin 16, power59Expr 1 12 k = power59_r1_12 k := by decide +kernel
lemma power59_r1_13_eq : ∀ k : Fin 16, power59Expr 1 13 k = power59_r1_13 k := by decide +kernel
lemma power59_r1_14_eq : ∀ k : Fin 16, power59Expr 1 14 k = power59_r1_14 k := by decide +kernel
lemma power59_r1_15_eq : ∀ k : Fin 16, power59Expr 1 15 k = power59_r1_15 k := by decide +kernel
lemma power59_r1_eq (i k : Fin 16) : power59Expr 1 i k = power59_r1 i k := by
  fin_cases i
  · exact power59_r1_0_eq k
  · exact power59_r1_1_eq k
  · exact power59_r1_2_eq k
  · exact power59_r1_3_eq k
  · exact power59_r1_4_eq k
  · exact power59_r1_5_eq k
  · exact power59_r1_6_eq k
  · exact power59_r1_7_eq k
  · exact power59_r1_8_eq k
  · exact power59_r1_9_eq k
  · exact power59_r1_10_eq k
  · exact power59_r1_11_eq k
  · exact power59_r1_12_eq k
  · exact power59_r1_13_eq k
  · exact power59_r1_14_eq k
  · exact power59_r1_15_eq k
lemma power59_r2_0_eq : ∀ k : Fin 16, power59Expr 2 0 k = power59_r2_0 k := by decide +kernel
lemma power59_r2_1_eq : ∀ k : Fin 16, power59Expr 2 1 k = power59_r2_1 k := by decide +kernel
lemma power59_r2_2_eq : ∀ k : Fin 16, power59Expr 2 2 k = power59_r2_2 k := by decide +kernel
lemma power59_r2_3_eq : ∀ k : Fin 16, power59Expr 2 3 k = power59_r2_3 k := by decide +kernel
lemma power59_r2_4_eq : ∀ k : Fin 16, power59Expr 2 4 k = power59_r2_4 k := by decide +kernel
lemma power59_r2_5_eq : ∀ k : Fin 16, power59Expr 2 5 k = power59_r2_5 k := by decide +kernel
lemma power59_r2_6_eq : ∀ k : Fin 16, power59Expr 2 6 k = power59_r2_6 k := by decide +kernel
lemma power59_r2_7_eq : ∀ k : Fin 16, power59Expr 2 7 k = power59_r2_7 k := by decide +kernel
lemma power59_r2_8_eq : ∀ k : Fin 16, power59Expr 2 8 k = power59_r2_8 k := by decide +kernel
lemma power59_r2_9_eq : ∀ k : Fin 16, power59Expr 2 9 k = power59_r2_9 k := by decide +kernel
lemma power59_r2_10_eq : ∀ k : Fin 16, power59Expr 2 10 k = power59_r2_10 k := by decide +kernel
lemma power59_r2_11_eq : ∀ k : Fin 16, power59Expr 2 11 k = power59_r2_11 k := by decide +kernel
lemma power59_r2_12_eq : ∀ k : Fin 16, power59Expr 2 12 k = power59_r2_12 k := by decide +kernel
lemma power59_r2_13_eq : ∀ k : Fin 16, power59Expr 2 13 k = power59_r2_13 k := by decide +kernel
lemma power59_r2_14_eq : ∀ k : Fin 16, power59Expr 2 14 k = power59_r2_14 k := by decide +kernel
lemma power59_r2_15_eq : ∀ k : Fin 16, power59Expr 2 15 k = power59_r2_15 k := by decide +kernel
lemma power59_r2_eq (i k : Fin 16) : power59Expr 2 i k = power59_r2 i k := by
  fin_cases i
  · exact power59_r2_0_eq k
  · exact power59_r2_1_eq k
  · exact power59_r2_2_eq k
  · exact power59_r2_3_eq k
  · exact power59_r2_4_eq k
  · exact power59_r2_5_eq k
  · exact power59_r2_6_eq k
  · exact power59_r2_7_eq k
  · exact power59_r2_8_eq k
  · exact power59_r2_9_eq k
  · exact power59_r2_10_eq k
  · exact power59_r2_11_eq k
  · exact power59_r2_12_eq k
  · exact power59_r2_13_eq k
  · exact power59_r2_14_eq k
  · exact power59_r2_15_eq k
lemma power59_r3_0_eq : ∀ k : Fin 16, power59Expr 3 0 k = power59_r3_0 k := by decide +kernel
lemma power59_r3_1_eq : ∀ k : Fin 16, power59Expr 3 1 k = power59_r3_1 k := by decide +kernel
lemma power59_r3_2_eq : ∀ k : Fin 16, power59Expr 3 2 k = power59_r3_2 k := by decide +kernel
lemma power59_r3_3_eq : ∀ k : Fin 16, power59Expr 3 3 k = power59_r3_3 k := by decide +kernel
lemma power59_r3_4_eq : ∀ k : Fin 16, power59Expr 3 4 k = power59_r3_4 k := by decide +kernel
lemma power59_r3_5_eq : ∀ k : Fin 16, power59Expr 3 5 k = power59_r3_5 k := by decide +kernel
lemma power59_r3_6_eq : ∀ k : Fin 16, power59Expr 3 6 k = power59_r3_6 k := by decide +kernel
lemma power59_r3_7_eq : ∀ k : Fin 16, power59Expr 3 7 k = power59_r3_7 k := by decide +kernel
lemma power59_r3_8_eq : ∀ k : Fin 16, power59Expr 3 8 k = power59_r3_8 k := by decide +kernel
lemma power59_r3_9_eq : ∀ k : Fin 16, power59Expr 3 9 k = power59_r3_9 k := by decide +kernel
lemma power59_r3_10_eq : ∀ k : Fin 16, power59Expr 3 10 k = power59_r3_10 k := by decide +kernel
lemma power59_r3_11_eq : ∀ k : Fin 16, power59Expr 3 11 k = power59_r3_11 k := by decide +kernel
lemma power59_r3_12_eq : ∀ k : Fin 16, power59Expr 3 12 k = power59_r3_12 k := by decide +kernel
lemma power59_r3_13_eq : ∀ k : Fin 16, power59Expr 3 13 k = power59_r3_13 k := by decide +kernel
lemma power59_r3_14_eq : ∀ k : Fin 16, power59Expr 3 14 k = power59_r3_14 k := by decide +kernel
lemma power59_r3_15_eq : ∀ k : Fin 16, power59Expr 3 15 k = power59_r3_15 k := by decide +kernel
lemma power59_r3_eq (i k : Fin 16) : power59Expr 3 i k = power59_r3 i k := by
  fin_cases i
  · exact power59_r3_0_eq k
  · exact power59_r3_1_eq k
  · exact power59_r3_2_eq k
  · exact power59_r3_3_eq k
  · exact power59_r3_4_eq k
  · exact power59_r3_5_eq k
  · exact power59_r3_6_eq k
  · exact power59_r3_7_eq k
  · exact power59_r3_8_eq k
  · exact power59_r3_9_eq k
  · exact power59_r3_10_eq k
  · exact power59_r3_11_eq k
  · exact power59_r3_12_eq k
  · exact power59_r3_13_eq k
  · exact power59_r3_14_eq k
  · exact power59_r3_15_eq k
lemma power59_r4_0_eq : ∀ k : Fin 16, power59Expr 4 0 k = power59_r4_0 k := by decide +kernel
lemma power59_r4_1_eq : ∀ k : Fin 16, power59Expr 4 1 k = power59_r4_1 k := by decide +kernel
lemma power59_r4_2_eq : ∀ k : Fin 16, power59Expr 4 2 k = power59_r4_2 k := by decide +kernel
lemma power59_r4_3_eq : ∀ k : Fin 16, power59Expr 4 3 k = power59_r4_3 k := by decide +kernel
lemma power59_r4_4_eq : ∀ k : Fin 16, power59Expr 4 4 k = power59_r4_4 k := by decide +kernel
lemma power59_r4_5_eq : ∀ k : Fin 16, power59Expr 4 5 k = power59_r4_5 k := by decide +kernel
lemma power59_r4_6_eq : ∀ k : Fin 16, power59Expr 4 6 k = power59_r4_6 k := by decide +kernel
lemma power59_r4_7_eq : ∀ k : Fin 16, power59Expr 4 7 k = power59_r4_7 k := by decide +kernel
lemma power59_r4_8_eq : ∀ k : Fin 16, power59Expr 4 8 k = power59_r4_8 k := by decide +kernel
lemma power59_r4_9_eq : ∀ k : Fin 16, power59Expr 4 9 k = power59_r4_9 k := by decide +kernel
lemma power59_r4_10_eq : ∀ k : Fin 16, power59Expr 4 10 k = power59_r4_10 k := by decide +kernel
lemma power59_r4_11_eq : ∀ k : Fin 16, power59Expr 4 11 k = power59_r4_11 k := by decide +kernel
lemma power59_r4_12_eq : ∀ k : Fin 16, power59Expr 4 12 k = power59_r4_12 k := by decide +kernel
lemma power59_r4_13_eq : ∀ k : Fin 16, power59Expr 4 13 k = power59_r4_13 k := by decide +kernel
lemma power59_r4_14_eq : ∀ k : Fin 16, power59Expr 4 14 k = power59_r4_14 k := by decide +kernel
lemma power59_r4_15_eq : ∀ k : Fin 16, power59Expr 4 15 k = power59_r4_15 k := by decide +kernel
lemma power59_r4_eq (i k : Fin 16) : power59Expr 4 i k = power59_r4 i k := by
  fin_cases i
  · exact power59_r4_0_eq k
  · exact power59_r4_1_eq k
  · exact power59_r4_2_eq k
  · exact power59_r4_3_eq k
  · exact power59_r4_4_eq k
  · exact power59_r4_5_eq k
  · exact power59_r4_6_eq k
  · exact power59_r4_7_eq k
  · exact power59_r4_8_eq k
  · exact power59_r4_9_eq k
  · exact power59_r4_10_eq k
  · exact power59_r4_11_eq k
  · exact power59_r4_12_eq k
  · exact power59_r4_13_eq k
  · exact power59_r4_14_eq k
  · exact power59_r4_15_eq k
lemma power59_r5_0_eq : ∀ k : Fin 16, power59Expr 5 0 k = power59_r5_0 k := by decide +kernel
lemma power59_r5_1_eq : ∀ k : Fin 16, power59Expr 5 1 k = power59_r5_1 k := by decide +kernel
lemma power59_r5_2_eq : ∀ k : Fin 16, power59Expr 5 2 k = power59_r5_2 k := by decide +kernel
lemma power59_r5_3_eq : ∀ k : Fin 16, power59Expr 5 3 k = power59_r5_3 k := by decide +kernel
lemma power59_r5_4_eq : ∀ k : Fin 16, power59Expr 5 4 k = power59_r5_4 k := by decide +kernel
lemma power59_r5_5_eq : ∀ k : Fin 16, power59Expr 5 5 k = power59_r5_5 k := by decide +kernel
lemma power59_r5_6_eq : ∀ k : Fin 16, power59Expr 5 6 k = power59_r5_6 k := by decide +kernel
lemma power59_r5_7_eq : ∀ k : Fin 16, power59Expr 5 7 k = power59_r5_7 k := by decide +kernel
lemma power59_r5_8_eq : ∀ k : Fin 16, power59Expr 5 8 k = power59_r5_8 k := by decide +kernel
lemma power59_r5_9_eq : ∀ k : Fin 16, power59Expr 5 9 k = power59_r5_9 k := by decide +kernel
lemma power59_r5_10_eq : ∀ k : Fin 16, power59Expr 5 10 k = power59_r5_10 k := by decide +kernel
lemma power59_r5_11_eq : ∀ k : Fin 16, power59Expr 5 11 k = power59_r5_11 k := by decide +kernel
lemma power59_r5_12_eq : ∀ k : Fin 16, power59Expr 5 12 k = power59_r5_12 k := by decide +kernel
lemma power59_r5_13_eq : ∀ k : Fin 16, power59Expr 5 13 k = power59_r5_13 k := by decide +kernel
lemma power59_r5_14_eq : ∀ k : Fin 16, power59Expr 5 14 k = power59_r5_14 k := by decide +kernel
lemma power59_r5_15_eq : ∀ k : Fin 16, power59Expr 5 15 k = power59_r5_15 k := by decide +kernel
lemma power59_r5_eq (i k : Fin 16) : power59Expr 5 i k = power59_r5 i k := by
  fin_cases i
  · exact power59_r5_0_eq k
  · exact power59_r5_1_eq k
  · exact power59_r5_2_eq k
  · exact power59_r5_3_eq k
  · exact power59_r5_4_eq k
  · exact power59_r5_5_eq k
  · exact power59_r5_6_eq k
  · exact power59_r5_7_eq k
  · exact power59_r5_8_eq k
  · exact power59_r5_9_eq k
  · exact power59_r5_10_eq k
  · exact power59_r5_11_eq k
  · exact power59_r5_12_eq k
  · exact power59_r5_13_eq k
  · exact power59_r5_14_eq k
  · exact power59_r5_15_eq k
lemma power59_eq (j : Fin 6) (i k : Fin 16) : power59Expr j i k = power59 j i k := by
  fin_cases j
  · exact power59_r0_eq i k
  · exact power59_r1_eq i k
  · exact power59_r2_eq i k
  · exact power59_r3_eq i k
  · exact power59_r4_eq i k
  · exact power59_r5_eq i k
lemma power59_contains (j : Fin 6) (i k : Fin 16) :
    (power59 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(59:ℕ))) := by
  rw [← power59_eq]
  unfold power59Expr
  convert exp_direct_step_g (power58_contains j i k) (gridRows_contains_g j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
lemma power60_r0_0_eq : ∀ k : Fin 16, power60Expr 0 0 k = power60_r0_0 k := by decide +kernel
lemma power60_r0_1_eq : ∀ k : Fin 16, power60Expr 0 1 k = power60_r0_1 k := by decide +kernel
lemma power60_r0_2_eq : ∀ k : Fin 16, power60Expr 0 2 k = power60_r0_2 k := by decide +kernel
lemma power60_r0_3_eq : ∀ k : Fin 16, power60Expr 0 3 k = power60_r0_3 k := by decide +kernel
lemma power60_r0_4_eq : ∀ k : Fin 16, power60Expr 0 4 k = power60_r0_4 k := by decide +kernel
lemma power60_r0_5_eq : ∀ k : Fin 16, power60Expr 0 5 k = power60_r0_5 k := by decide +kernel
lemma power60_r0_6_eq : ∀ k : Fin 16, power60Expr 0 6 k = power60_r0_6 k := by decide +kernel
lemma power60_r0_7_eq : ∀ k : Fin 16, power60Expr 0 7 k = power60_r0_7 k := by decide +kernel
lemma power60_r0_8_eq : ∀ k : Fin 16, power60Expr 0 8 k = power60_r0_8 k := by decide +kernel
lemma power60_r0_9_eq : ∀ k : Fin 16, power60Expr 0 9 k = power60_r0_9 k := by decide +kernel
lemma power60_r0_10_eq : ∀ k : Fin 16, power60Expr 0 10 k = power60_r0_10 k := by decide +kernel
lemma power60_r0_11_eq : ∀ k : Fin 16, power60Expr 0 11 k = power60_r0_11 k := by decide +kernel
lemma power60_r0_12_eq : ∀ k : Fin 16, power60Expr 0 12 k = power60_r0_12 k := by decide +kernel
lemma power60_r0_13_eq : ∀ k : Fin 16, power60Expr 0 13 k = power60_r0_13 k := by decide +kernel
lemma power60_r0_14_eq : ∀ k : Fin 16, power60Expr 0 14 k = power60_r0_14 k := by decide +kernel
lemma power60_r0_15_eq : ∀ k : Fin 16, power60Expr 0 15 k = power60_r0_15 k := by decide +kernel
lemma power60_r0_eq (i k : Fin 16) : power60Expr 0 i k = power60_r0 i k := by
  fin_cases i
  · exact power60_r0_0_eq k
  · exact power60_r0_1_eq k
  · exact power60_r0_2_eq k
  · exact power60_r0_3_eq k
  · exact power60_r0_4_eq k
  · exact power60_r0_5_eq k
  · exact power60_r0_6_eq k
  · exact power60_r0_7_eq k
  · exact power60_r0_8_eq k
  · exact power60_r0_9_eq k
  · exact power60_r0_10_eq k
  · exact power60_r0_11_eq k
  · exact power60_r0_12_eq k
  · exact power60_r0_13_eq k
  · exact power60_r0_14_eq k
  · exact power60_r0_15_eq k
lemma power60_r1_0_eq : ∀ k : Fin 16, power60Expr 1 0 k = power60_r1_0 k := by decide +kernel
lemma power60_r1_1_eq : ∀ k : Fin 16, power60Expr 1 1 k = power60_r1_1 k := by decide +kernel
lemma power60_r1_2_eq : ∀ k : Fin 16, power60Expr 1 2 k = power60_r1_2 k := by decide +kernel
lemma power60_r1_3_eq : ∀ k : Fin 16, power60Expr 1 3 k = power60_r1_3 k := by decide +kernel
lemma power60_r1_4_eq : ∀ k : Fin 16, power60Expr 1 4 k = power60_r1_4 k := by decide +kernel
lemma power60_r1_5_eq : ∀ k : Fin 16, power60Expr 1 5 k = power60_r1_5 k := by decide +kernel
lemma power60_r1_6_eq : ∀ k : Fin 16, power60Expr 1 6 k = power60_r1_6 k := by decide +kernel
lemma power60_r1_7_eq : ∀ k : Fin 16, power60Expr 1 7 k = power60_r1_7 k := by decide +kernel
lemma power60_r1_8_eq : ∀ k : Fin 16, power60Expr 1 8 k = power60_r1_8 k := by decide +kernel
lemma power60_r1_9_eq : ∀ k : Fin 16, power60Expr 1 9 k = power60_r1_9 k := by decide +kernel
lemma power60_r1_10_eq : ∀ k : Fin 16, power60Expr 1 10 k = power60_r1_10 k := by decide +kernel
lemma power60_r1_11_eq : ∀ k : Fin 16, power60Expr 1 11 k = power60_r1_11 k := by decide +kernel
lemma power60_r1_12_eq : ∀ k : Fin 16, power60Expr 1 12 k = power60_r1_12 k := by decide +kernel
lemma power60_r1_13_eq : ∀ k : Fin 16, power60Expr 1 13 k = power60_r1_13 k := by decide +kernel
lemma power60_r1_14_eq : ∀ k : Fin 16, power60Expr 1 14 k = power60_r1_14 k := by decide +kernel
lemma power60_r1_15_eq : ∀ k : Fin 16, power60Expr 1 15 k = power60_r1_15 k := by decide +kernel
lemma power60_r1_eq (i k : Fin 16) : power60Expr 1 i k = power60_r1 i k := by
  fin_cases i
  · exact power60_r1_0_eq k
  · exact power60_r1_1_eq k
  · exact power60_r1_2_eq k
  · exact power60_r1_3_eq k
  · exact power60_r1_4_eq k
  · exact power60_r1_5_eq k
  · exact power60_r1_6_eq k
  · exact power60_r1_7_eq k
  · exact power60_r1_8_eq k
  · exact power60_r1_9_eq k
  · exact power60_r1_10_eq k
  · exact power60_r1_11_eq k
  · exact power60_r1_12_eq k
  · exact power60_r1_13_eq k
  · exact power60_r1_14_eq k
  · exact power60_r1_15_eq k
lemma power60_r2_0_eq : ∀ k : Fin 16, power60Expr 2 0 k = power60_r2_0 k := by decide +kernel
lemma power60_r2_1_eq : ∀ k : Fin 16, power60Expr 2 1 k = power60_r2_1 k := by decide +kernel
lemma power60_r2_2_eq : ∀ k : Fin 16, power60Expr 2 2 k = power60_r2_2 k := by decide +kernel
lemma power60_r2_3_eq : ∀ k : Fin 16, power60Expr 2 3 k = power60_r2_3 k := by decide +kernel
lemma power60_r2_4_eq : ∀ k : Fin 16, power60Expr 2 4 k = power60_r2_4 k := by decide +kernel
lemma power60_r2_5_eq : ∀ k : Fin 16, power60Expr 2 5 k = power60_r2_5 k := by decide +kernel
lemma power60_r2_6_eq : ∀ k : Fin 16, power60Expr 2 6 k = power60_r2_6 k := by decide +kernel
lemma power60_r2_7_eq : ∀ k : Fin 16, power60Expr 2 7 k = power60_r2_7 k := by decide +kernel
lemma power60_r2_8_eq : ∀ k : Fin 16, power60Expr 2 8 k = power60_r2_8 k := by decide +kernel
lemma power60_r2_9_eq : ∀ k : Fin 16, power60Expr 2 9 k = power60_r2_9 k := by decide +kernel
lemma power60_r2_10_eq : ∀ k : Fin 16, power60Expr 2 10 k = power60_r2_10 k := by decide +kernel
lemma power60_r2_11_eq : ∀ k : Fin 16, power60Expr 2 11 k = power60_r2_11 k := by decide +kernel
lemma power60_r2_12_eq : ∀ k : Fin 16, power60Expr 2 12 k = power60_r2_12 k := by decide +kernel
lemma power60_r2_13_eq : ∀ k : Fin 16, power60Expr 2 13 k = power60_r2_13 k := by decide +kernel
lemma power60_r2_14_eq : ∀ k : Fin 16, power60Expr 2 14 k = power60_r2_14 k := by decide +kernel
lemma power60_r2_15_eq : ∀ k : Fin 16, power60Expr 2 15 k = power60_r2_15 k := by decide +kernel
lemma power60_r2_eq (i k : Fin 16) : power60Expr 2 i k = power60_r2 i k := by
  fin_cases i
  · exact power60_r2_0_eq k
  · exact power60_r2_1_eq k
  · exact power60_r2_2_eq k
  · exact power60_r2_3_eq k
  · exact power60_r2_4_eq k
  · exact power60_r2_5_eq k
  · exact power60_r2_6_eq k
  · exact power60_r2_7_eq k
  · exact power60_r2_8_eq k
  · exact power60_r2_9_eq k
  · exact power60_r2_10_eq k
  · exact power60_r2_11_eq k
  · exact power60_r2_12_eq k
  · exact power60_r2_13_eq k
  · exact power60_r2_14_eq k
  · exact power60_r2_15_eq k
lemma power60_r3_0_eq : ∀ k : Fin 16, power60Expr 3 0 k = power60_r3_0 k := by decide +kernel
lemma power60_r3_1_eq : ∀ k : Fin 16, power60Expr 3 1 k = power60_r3_1 k := by decide +kernel
lemma power60_r3_2_eq : ∀ k : Fin 16, power60Expr 3 2 k = power60_r3_2 k := by decide +kernel
lemma power60_r3_3_eq : ∀ k : Fin 16, power60Expr 3 3 k = power60_r3_3 k := by decide +kernel
lemma power60_r3_4_eq : ∀ k : Fin 16, power60Expr 3 4 k = power60_r3_4 k := by decide +kernel
lemma power60_r3_5_eq : ∀ k : Fin 16, power60Expr 3 5 k = power60_r3_5 k := by decide +kernel
lemma power60_r3_6_eq : ∀ k : Fin 16, power60Expr 3 6 k = power60_r3_6 k := by decide +kernel
lemma power60_r3_7_eq : ∀ k : Fin 16, power60Expr 3 7 k = power60_r3_7 k := by decide +kernel
lemma power60_r3_8_eq : ∀ k : Fin 16, power60Expr 3 8 k = power60_r3_8 k := by decide +kernel
lemma power60_r3_9_eq : ∀ k : Fin 16, power60Expr 3 9 k = power60_r3_9 k := by decide +kernel
lemma power60_r3_10_eq : ∀ k : Fin 16, power60Expr 3 10 k = power60_r3_10 k := by decide +kernel
lemma power60_r3_11_eq : ∀ k : Fin 16, power60Expr 3 11 k = power60_r3_11 k := by decide +kernel
lemma power60_r3_12_eq : ∀ k : Fin 16, power60Expr 3 12 k = power60_r3_12 k := by decide +kernel
lemma power60_r3_13_eq : ∀ k : Fin 16, power60Expr 3 13 k = power60_r3_13 k := by decide +kernel
lemma power60_r3_14_eq : ∀ k : Fin 16, power60Expr 3 14 k = power60_r3_14 k := by decide +kernel
lemma power60_r3_15_eq : ∀ k : Fin 16, power60Expr 3 15 k = power60_r3_15 k := by decide +kernel
lemma power60_r3_eq (i k : Fin 16) : power60Expr 3 i k = power60_r3 i k := by
  fin_cases i
  · exact power60_r3_0_eq k
  · exact power60_r3_1_eq k
  · exact power60_r3_2_eq k
  · exact power60_r3_3_eq k
  · exact power60_r3_4_eq k
  · exact power60_r3_5_eq k
  · exact power60_r3_6_eq k
  · exact power60_r3_7_eq k
  · exact power60_r3_8_eq k
  · exact power60_r3_9_eq k
  · exact power60_r3_10_eq k
  · exact power60_r3_11_eq k
  · exact power60_r3_12_eq k
  · exact power60_r3_13_eq k
  · exact power60_r3_14_eq k
  · exact power60_r3_15_eq k
lemma power60_r4_0_eq : ∀ k : Fin 16, power60Expr 4 0 k = power60_r4_0 k := by decide +kernel
lemma power60_r4_1_eq : ∀ k : Fin 16, power60Expr 4 1 k = power60_r4_1 k := by decide +kernel
lemma power60_r4_2_eq : ∀ k : Fin 16, power60Expr 4 2 k = power60_r4_2 k := by decide +kernel
lemma power60_r4_3_eq : ∀ k : Fin 16, power60Expr 4 3 k = power60_r4_3 k := by decide +kernel
lemma power60_r4_4_eq : ∀ k : Fin 16, power60Expr 4 4 k = power60_r4_4 k := by decide +kernel
lemma power60_r4_5_eq : ∀ k : Fin 16, power60Expr 4 5 k = power60_r4_5 k := by decide +kernel
lemma power60_r4_6_eq : ∀ k : Fin 16, power60Expr 4 6 k = power60_r4_6 k := by decide +kernel
lemma power60_r4_7_eq : ∀ k : Fin 16, power60Expr 4 7 k = power60_r4_7 k := by decide +kernel
lemma power60_r4_8_eq : ∀ k : Fin 16, power60Expr 4 8 k = power60_r4_8 k := by decide +kernel
lemma power60_r4_9_eq : ∀ k : Fin 16, power60Expr 4 9 k = power60_r4_9 k := by decide +kernel
lemma power60_r4_10_eq : ∀ k : Fin 16, power60Expr 4 10 k = power60_r4_10 k := by decide +kernel
lemma power60_r4_11_eq : ∀ k : Fin 16, power60Expr 4 11 k = power60_r4_11 k := by decide +kernel
lemma power60_r4_12_eq : ∀ k : Fin 16, power60Expr 4 12 k = power60_r4_12 k := by decide +kernel
lemma power60_r4_13_eq : ∀ k : Fin 16, power60Expr 4 13 k = power60_r4_13 k := by decide +kernel
lemma power60_r4_14_eq : ∀ k : Fin 16, power60Expr 4 14 k = power60_r4_14 k := by decide +kernel
lemma power60_r4_15_eq : ∀ k : Fin 16, power60Expr 4 15 k = power60_r4_15 k := by decide +kernel
lemma power60_r4_eq (i k : Fin 16) : power60Expr 4 i k = power60_r4 i k := by
  fin_cases i
  · exact power60_r4_0_eq k
  · exact power60_r4_1_eq k
  · exact power60_r4_2_eq k
  · exact power60_r4_3_eq k
  · exact power60_r4_4_eq k
  · exact power60_r4_5_eq k
  · exact power60_r4_6_eq k
  · exact power60_r4_7_eq k
  · exact power60_r4_8_eq k
  · exact power60_r4_9_eq k
  · exact power60_r4_10_eq k
  · exact power60_r4_11_eq k
  · exact power60_r4_12_eq k
  · exact power60_r4_13_eq k
  · exact power60_r4_14_eq k
  · exact power60_r4_15_eq k
lemma power60_r5_0_eq : ∀ k : Fin 16, power60Expr 5 0 k = power60_r5_0 k := by decide +kernel
lemma power60_r5_1_eq : ∀ k : Fin 16, power60Expr 5 1 k = power60_r5_1 k := by decide +kernel
lemma power60_r5_2_eq : ∀ k : Fin 16, power60Expr 5 2 k = power60_r5_2 k := by decide +kernel
lemma power60_r5_3_eq : ∀ k : Fin 16, power60Expr 5 3 k = power60_r5_3 k := by decide +kernel
lemma power60_r5_4_eq : ∀ k : Fin 16, power60Expr 5 4 k = power60_r5_4 k := by decide +kernel
lemma power60_r5_5_eq : ∀ k : Fin 16, power60Expr 5 5 k = power60_r5_5 k := by decide +kernel
lemma power60_r5_6_eq : ∀ k : Fin 16, power60Expr 5 6 k = power60_r5_6 k := by decide +kernel
lemma power60_r5_7_eq : ∀ k : Fin 16, power60Expr 5 7 k = power60_r5_7 k := by decide +kernel
lemma power60_r5_8_eq : ∀ k : Fin 16, power60Expr 5 8 k = power60_r5_8 k := by decide +kernel
lemma power60_r5_9_eq : ∀ k : Fin 16, power60Expr 5 9 k = power60_r5_9 k := by decide +kernel
lemma power60_r5_10_eq : ∀ k : Fin 16, power60Expr 5 10 k = power60_r5_10 k := by decide +kernel
lemma power60_r5_11_eq : ∀ k : Fin 16, power60Expr 5 11 k = power60_r5_11 k := by decide +kernel
lemma power60_r5_12_eq : ∀ k : Fin 16, power60Expr 5 12 k = power60_r5_12 k := by decide +kernel
lemma power60_r5_13_eq : ∀ k : Fin 16, power60Expr 5 13 k = power60_r5_13 k := by decide +kernel
lemma power60_r5_14_eq : ∀ k : Fin 16, power60Expr 5 14 k = power60_r5_14 k := by decide +kernel
lemma power60_r5_15_eq : ∀ k : Fin 16, power60Expr 5 15 k = power60_r5_15 k := by decide +kernel
lemma power60_r5_eq (i k : Fin 16) : power60Expr 5 i k = power60_r5 i k := by
  fin_cases i
  · exact power60_r5_0_eq k
  · exact power60_r5_1_eq k
  · exact power60_r5_2_eq k
  · exact power60_r5_3_eq k
  · exact power60_r5_4_eq k
  · exact power60_r5_5_eq k
  · exact power60_r5_6_eq k
  · exact power60_r5_7_eq k
  · exact power60_r5_8_eq k
  · exact power60_r5_9_eq k
  · exact power60_r5_10_eq k
  · exact power60_r5_11_eq k
  · exact power60_r5_12_eq k
  · exact power60_r5_13_eq k
  · exact power60_r5_14_eq k
  · exact power60_r5_15_eq k
lemma power60_eq (j : Fin 6) (i k : Fin 16) : power60Expr j i k = power60 j i k := by
  fin_cases j
  · exact power60_r0_eq i k
  · exact power60_r1_eq i k
  · exact power60_r2_eq i k
  · exact power60_r3_eq i k
  · exact power60_r4_eq i k
  · exact power60_r5_eq i k
lemma power60_contains (j : Fin 6) (i k : Fin 16) :
    (power60 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(60:ℕ))) := by
  rw [← power60_eq]
  unfold power60Expr
  convert exp_direct_step_g (power59_contains j i k) (gridRows_contains_g j i k).2.2.2.1 using 1
  all_goals try with_reducible_and_instances rfl
  norm_num
end SharpPlanar.CachedData

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_Columns60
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
lemma column60_0_r0_0_eq : ∀ k : Fin 16, column60_0Expr 0 0 k = column60_0_r0_0 k := by decide +kernel
lemma column60_0_r0_1_eq : ∀ k : Fin 16, column60_0Expr 0 1 k = column60_0_r0_1 k := by decide +kernel
lemma column60_0_r0_2_eq : ∀ k : Fin 16, column60_0Expr 0 2 k = column60_0_r0_2 k := by decide +kernel
lemma column60_0_r0_3_eq : ∀ k : Fin 16, column60_0Expr 0 3 k = column60_0_r0_3 k := by decide +kernel
lemma column60_0_r0_4_eq : ∀ k : Fin 16, column60_0Expr 0 4 k = column60_0_r0_4 k := by decide +kernel
lemma column60_0_r0_5_eq : ∀ k : Fin 16, column60_0Expr 0 5 k = column60_0_r0_5 k := by decide +kernel
lemma column60_0_r0_6_eq : ∀ k : Fin 16, column60_0Expr 0 6 k = column60_0_r0_6 k := by decide +kernel
lemma column60_0_r0_7_eq : ∀ k : Fin 16, column60_0Expr 0 7 k = column60_0_r0_7 k := by decide +kernel
lemma column60_0_r0_8_eq : ∀ k : Fin 16, column60_0Expr 0 8 k = column60_0_r0_8 k := by decide +kernel
lemma column60_0_r0_9_eq : ∀ k : Fin 16, column60_0Expr 0 9 k = column60_0_r0_9 k := by decide +kernel
lemma column60_0_r0_10_eq : ∀ k : Fin 16, column60_0Expr 0 10 k = column60_0_r0_10 k := by decide +kernel
lemma column60_0_r0_11_eq : ∀ k : Fin 16, column60_0Expr 0 11 k = column60_0_r0_11 k := by decide +kernel
lemma column60_0_r0_12_eq : ∀ k : Fin 16, column60_0Expr 0 12 k = column60_0_r0_12 k := by decide +kernel
lemma column60_0_r0_13_eq : ∀ k : Fin 16, column60_0Expr 0 13 k = column60_0_r0_13 k := by decide +kernel
lemma column60_0_r0_14_eq : ∀ k : Fin 16, column60_0Expr 0 14 k = column60_0_r0_14 k := by decide +kernel
lemma column60_0_r0_15_eq : ∀ k : Fin 16, column60_0Expr 0 15 k = column60_0_r0_15 k := by decide +kernel
lemma column60_0_r0_eq (i k : Fin 16) : column60_0Expr 0 i k = column60_0_r0 i k := by
  fin_cases i
  · exact column60_0_r0_0_eq k
  · exact column60_0_r0_1_eq k
  · exact column60_0_r0_2_eq k
  · exact column60_0_r0_3_eq k
  · exact column60_0_r0_4_eq k
  · exact column60_0_r0_5_eq k
  · exact column60_0_r0_6_eq k
  · exact column60_0_r0_7_eq k
  · exact column60_0_r0_8_eq k
  · exact column60_0_r0_9_eq k
  · exact column60_0_r0_10_eq k
  · exact column60_0_r0_11_eq k
  · exact column60_0_r0_12_eq k
  · exact column60_0_r0_13_eq k
  · exact column60_0_r0_14_eq k
  · exact column60_0_r0_15_eq k
lemma column60_0_r1_0_eq : ∀ k : Fin 16, column60_0Expr 1 0 k = column60_0_r1_0 k := by decide +kernel
lemma column60_0_r1_1_eq : ∀ k : Fin 16, column60_0Expr 1 1 k = column60_0_r1_1 k := by decide +kernel
lemma column60_0_r1_2_eq : ∀ k : Fin 16, column60_0Expr 1 2 k = column60_0_r1_2 k := by decide +kernel
lemma column60_0_r1_3_eq : ∀ k : Fin 16, column60_0Expr 1 3 k = column60_0_r1_3 k := by decide +kernel
lemma column60_0_r1_4_eq : ∀ k : Fin 16, column60_0Expr 1 4 k = column60_0_r1_4 k := by decide +kernel
lemma column60_0_r1_5_eq : ∀ k : Fin 16, column60_0Expr 1 5 k = column60_0_r1_5 k := by decide +kernel
lemma column60_0_r1_6_eq : ∀ k : Fin 16, column60_0Expr 1 6 k = column60_0_r1_6 k := by decide +kernel
lemma column60_0_r1_7_eq : ∀ k : Fin 16, column60_0Expr 1 7 k = column60_0_r1_7 k := by decide +kernel
lemma column60_0_r1_8_eq : ∀ k : Fin 16, column60_0Expr 1 8 k = column60_0_r1_8 k := by decide +kernel
lemma column60_0_r1_9_eq : ∀ k : Fin 16, column60_0Expr 1 9 k = column60_0_r1_9 k := by decide +kernel
lemma column60_0_r1_10_eq : ∀ k : Fin 16, column60_0Expr 1 10 k = column60_0_r1_10 k := by decide +kernel
lemma column60_0_r1_11_eq : ∀ k : Fin 16, column60_0Expr 1 11 k = column60_0_r1_11 k := by decide +kernel
lemma column60_0_r1_12_eq : ∀ k : Fin 16, column60_0Expr 1 12 k = column60_0_r1_12 k := by decide +kernel
lemma column60_0_r1_13_eq : ∀ k : Fin 16, column60_0Expr 1 13 k = column60_0_r1_13 k := by decide +kernel
lemma column60_0_r1_14_eq : ∀ k : Fin 16, column60_0Expr 1 14 k = column60_0_r1_14 k := by decide +kernel
lemma column60_0_r1_15_eq : ∀ k : Fin 16, column60_0Expr 1 15 k = column60_0_r1_15 k := by decide +kernel
lemma column60_0_r1_eq (i k : Fin 16) : column60_0Expr 1 i k = column60_0_r1 i k := by
  fin_cases i
  · exact column60_0_r1_0_eq k
  · exact column60_0_r1_1_eq k
  · exact column60_0_r1_2_eq k
  · exact column60_0_r1_3_eq k
  · exact column60_0_r1_4_eq k
  · exact column60_0_r1_5_eq k
  · exact column60_0_r1_6_eq k
  · exact column60_0_r1_7_eq k
  · exact column60_0_r1_8_eq k
  · exact column60_0_r1_9_eq k
  · exact column60_0_r1_10_eq k
  · exact column60_0_r1_11_eq k
  · exact column60_0_r1_12_eq k
  · exact column60_0_r1_13_eq k
  · exact column60_0_r1_14_eq k
  · exact column60_0_r1_15_eq k
lemma column60_0_r2_0_eq : ∀ k : Fin 16, column60_0Expr 2 0 k = column60_0_r2_0 k := by decide +kernel
lemma column60_0_r2_1_eq : ∀ k : Fin 16, column60_0Expr 2 1 k = column60_0_r2_1 k := by decide +kernel
lemma column60_0_r2_2_eq : ∀ k : Fin 16, column60_0Expr 2 2 k = column60_0_r2_2 k := by decide +kernel
lemma column60_0_r2_3_eq : ∀ k : Fin 16, column60_0Expr 2 3 k = column60_0_r2_3 k := by decide +kernel
lemma column60_0_r2_4_eq : ∀ k : Fin 16, column60_0Expr 2 4 k = column60_0_r2_4 k := by decide +kernel
lemma column60_0_r2_5_eq : ∀ k : Fin 16, column60_0Expr 2 5 k = column60_0_r2_5 k := by decide +kernel
lemma column60_0_r2_6_eq : ∀ k : Fin 16, column60_0Expr 2 6 k = column60_0_r2_6 k := by decide +kernel
lemma column60_0_r2_7_eq : ∀ k : Fin 16, column60_0Expr 2 7 k = column60_0_r2_7 k := by decide +kernel
lemma column60_0_r2_8_eq : ∀ k : Fin 16, column60_0Expr 2 8 k = column60_0_r2_8 k := by decide +kernel
lemma column60_0_r2_9_eq : ∀ k : Fin 16, column60_0Expr 2 9 k = column60_0_r2_9 k := by decide +kernel
lemma column60_0_r2_10_eq : ∀ k : Fin 16, column60_0Expr 2 10 k = column60_0_r2_10 k := by decide +kernel
lemma column60_0_r2_11_eq : ∀ k : Fin 16, column60_0Expr 2 11 k = column60_0_r2_11 k := by decide +kernel
lemma column60_0_r2_12_eq : ∀ k : Fin 16, column60_0Expr 2 12 k = column60_0_r2_12 k := by decide +kernel
lemma column60_0_r2_13_eq : ∀ k : Fin 16, column60_0Expr 2 13 k = column60_0_r2_13 k := by decide +kernel
lemma column60_0_r2_14_eq : ∀ k : Fin 16, column60_0Expr 2 14 k = column60_0_r2_14 k := by decide +kernel
lemma column60_0_r2_15_eq : ∀ k : Fin 16, column60_0Expr 2 15 k = column60_0_r2_15 k := by decide +kernel
lemma column60_0_r2_eq (i k : Fin 16) : column60_0Expr 2 i k = column60_0_r2 i k := by
  fin_cases i
  · exact column60_0_r2_0_eq k
  · exact column60_0_r2_1_eq k
  · exact column60_0_r2_2_eq k
  · exact column60_0_r2_3_eq k
  · exact column60_0_r2_4_eq k
  · exact column60_0_r2_5_eq k
  · exact column60_0_r2_6_eq k
  · exact column60_0_r2_7_eq k
  · exact column60_0_r2_8_eq k
  · exact column60_0_r2_9_eq k
  · exact column60_0_r2_10_eq k
  · exact column60_0_r2_11_eq k
  · exact column60_0_r2_12_eq k
  · exact column60_0_r2_13_eq k
  · exact column60_0_r2_14_eq k
  · exact column60_0_r2_15_eq k
lemma column60_0_r3_0_eq : ∀ k : Fin 16, column60_0Expr 3 0 k = column60_0_r3_0 k := by decide +kernel
lemma column60_0_r3_1_eq : ∀ k : Fin 16, column60_0Expr 3 1 k = column60_0_r3_1 k := by decide +kernel
lemma column60_0_r3_2_eq : ∀ k : Fin 16, column60_0Expr 3 2 k = column60_0_r3_2 k := by decide +kernel
lemma column60_0_r3_3_eq : ∀ k : Fin 16, column60_0Expr 3 3 k = column60_0_r3_3 k := by decide +kernel
lemma column60_0_r3_4_eq : ∀ k : Fin 16, column60_0Expr 3 4 k = column60_0_r3_4 k := by decide +kernel
lemma column60_0_r3_5_eq : ∀ k : Fin 16, column60_0Expr 3 5 k = column60_0_r3_5 k := by decide +kernel
lemma column60_0_r3_6_eq : ∀ k : Fin 16, column60_0Expr 3 6 k = column60_0_r3_6 k := by decide +kernel
lemma column60_0_r3_7_eq : ∀ k : Fin 16, column60_0Expr 3 7 k = column60_0_r3_7 k := by decide +kernel
lemma column60_0_r3_8_eq : ∀ k : Fin 16, column60_0Expr 3 8 k = column60_0_r3_8 k := by decide +kernel
lemma column60_0_r3_9_eq : ∀ k : Fin 16, column60_0Expr 3 9 k = column60_0_r3_9 k := by decide +kernel
lemma column60_0_r3_10_eq : ∀ k : Fin 16, column60_0Expr 3 10 k = column60_0_r3_10 k := by decide +kernel
lemma column60_0_r3_11_eq : ∀ k : Fin 16, column60_0Expr 3 11 k = column60_0_r3_11 k := by decide +kernel
lemma column60_0_r3_12_eq : ∀ k : Fin 16, column60_0Expr 3 12 k = column60_0_r3_12 k := by decide +kernel
lemma column60_0_r3_13_eq : ∀ k : Fin 16, column60_0Expr 3 13 k = column60_0_r3_13 k := by decide +kernel
lemma column60_0_r3_14_eq : ∀ k : Fin 16, column60_0Expr 3 14 k = column60_0_r3_14 k := by decide +kernel
lemma column60_0_r3_15_eq : ∀ k : Fin 16, column60_0Expr 3 15 k = column60_0_r3_15 k := by decide +kernel
lemma column60_0_r3_eq (i k : Fin 16) : column60_0Expr 3 i k = column60_0_r3 i k := by
  fin_cases i
  · exact column60_0_r3_0_eq k
  · exact column60_0_r3_1_eq k
  · exact column60_0_r3_2_eq k
  · exact column60_0_r3_3_eq k
  · exact column60_0_r3_4_eq k
  · exact column60_0_r3_5_eq k
  · exact column60_0_r3_6_eq k
  · exact column60_0_r3_7_eq k
  · exact column60_0_r3_8_eq k
  · exact column60_0_r3_9_eq k
  · exact column60_0_r3_10_eq k
  · exact column60_0_r3_11_eq k
  · exact column60_0_r3_12_eq k
  · exact column60_0_r3_13_eq k
  · exact column60_0_r3_14_eq k
  · exact column60_0_r3_15_eq k
lemma column60_0_r4_0_eq : ∀ k : Fin 16, column60_0Expr 4 0 k = column60_0_r4_0 k := by decide +kernel
lemma column60_0_r4_1_eq : ∀ k : Fin 16, column60_0Expr 4 1 k = column60_0_r4_1 k := by decide +kernel
lemma column60_0_r4_2_eq : ∀ k : Fin 16, column60_0Expr 4 2 k = column60_0_r4_2 k := by decide +kernel
lemma column60_0_r4_3_eq : ∀ k : Fin 16, column60_0Expr 4 3 k = column60_0_r4_3 k := by decide +kernel
lemma column60_0_r4_4_eq : ∀ k : Fin 16, column60_0Expr 4 4 k = column60_0_r4_4 k := by decide +kernel
lemma column60_0_r4_5_eq : ∀ k : Fin 16, column60_0Expr 4 5 k = column60_0_r4_5 k := by decide +kernel
lemma column60_0_r4_6_eq : ∀ k : Fin 16, column60_0Expr 4 6 k = column60_0_r4_6 k := by decide +kernel
lemma column60_0_r4_7_eq : ∀ k : Fin 16, column60_0Expr 4 7 k = column60_0_r4_7 k := by decide +kernel
lemma column60_0_r4_8_eq : ∀ k : Fin 16, column60_0Expr 4 8 k = column60_0_r4_8 k := by decide +kernel
lemma column60_0_r4_9_eq : ∀ k : Fin 16, column60_0Expr 4 9 k = column60_0_r4_9 k := by decide +kernel
lemma column60_0_r4_10_eq : ∀ k : Fin 16, column60_0Expr 4 10 k = column60_0_r4_10 k := by decide +kernel
lemma column60_0_r4_11_eq : ∀ k : Fin 16, column60_0Expr 4 11 k = column60_0_r4_11 k := by decide +kernel
lemma column60_0_r4_12_eq : ∀ k : Fin 16, column60_0Expr 4 12 k = column60_0_r4_12 k := by decide +kernel
lemma column60_0_r4_13_eq : ∀ k : Fin 16, column60_0Expr 4 13 k = column60_0_r4_13 k := by decide +kernel
lemma column60_0_r4_14_eq : ∀ k : Fin 16, column60_0Expr 4 14 k = column60_0_r4_14 k := by decide +kernel
lemma column60_0_r4_15_eq : ∀ k : Fin 16, column60_0Expr 4 15 k = column60_0_r4_15 k := by decide +kernel
lemma column60_0_r4_eq (i k : Fin 16) : column60_0Expr 4 i k = column60_0_r4 i k := by
  fin_cases i
  · exact column60_0_r4_0_eq k
  · exact column60_0_r4_1_eq k
  · exact column60_0_r4_2_eq k
  · exact column60_0_r4_3_eq k
  · exact column60_0_r4_4_eq k
  · exact column60_0_r4_5_eq k
  · exact column60_0_r4_6_eq k
  · exact column60_0_r4_7_eq k
  · exact column60_0_r4_8_eq k
  · exact column60_0_r4_9_eq k
  · exact column60_0_r4_10_eq k
  · exact column60_0_r4_11_eq k
  · exact column60_0_r4_12_eq k
  · exact column60_0_r4_13_eq k
  · exact column60_0_r4_14_eq k
  · exact column60_0_r4_15_eq k
lemma column60_0_r5_0_eq : ∀ k : Fin 16, column60_0Expr 5 0 k = column60_0_r5_0 k := by decide +kernel
lemma column60_0_r5_1_eq : ∀ k : Fin 16, column60_0Expr 5 1 k = column60_0_r5_1 k := by decide +kernel
lemma column60_0_r5_2_eq : ∀ k : Fin 16, column60_0Expr 5 2 k = column60_0_r5_2 k := by decide +kernel
lemma column60_0_r5_3_eq : ∀ k : Fin 16, column60_0Expr 5 3 k = column60_0_r5_3 k := by decide +kernel
lemma column60_0_r5_4_eq : ∀ k : Fin 16, column60_0Expr 5 4 k = column60_0_r5_4 k := by decide +kernel
lemma column60_0_r5_5_eq : ∀ k : Fin 16, column60_0Expr 5 5 k = column60_0_r5_5 k := by decide +kernel
lemma column60_0_r5_6_eq : ∀ k : Fin 16, column60_0Expr 5 6 k = column60_0_r5_6 k := by decide +kernel
lemma column60_0_r5_7_eq : ∀ k : Fin 16, column60_0Expr 5 7 k = column60_0_r5_7 k := by decide +kernel
lemma column60_0_r5_8_eq : ∀ k : Fin 16, column60_0Expr 5 8 k = column60_0_r5_8 k := by decide +kernel
lemma column60_0_r5_9_eq : ∀ k : Fin 16, column60_0Expr 5 9 k = column60_0_r5_9 k := by decide +kernel
lemma column60_0_r5_10_eq : ∀ k : Fin 16, column60_0Expr 5 10 k = column60_0_r5_10 k := by decide +kernel
lemma column60_0_r5_11_eq : ∀ k : Fin 16, column60_0Expr 5 11 k = column60_0_r5_11 k := by decide +kernel
lemma column60_0_r5_12_eq : ∀ k : Fin 16, column60_0Expr 5 12 k = column60_0_r5_12 k := by decide +kernel
lemma column60_0_r5_13_eq : ∀ k : Fin 16, column60_0Expr 5 13 k = column60_0_r5_13 k := by decide +kernel
lemma column60_0_r5_14_eq : ∀ k : Fin 16, column60_0Expr 5 14 k = column60_0_r5_14 k := by decide +kernel
lemma column60_0_r5_15_eq : ∀ k : Fin 16, column60_0Expr 5 15 k = column60_0_r5_15 k := by decide +kernel
lemma column60_0_r5_eq (i k : Fin 16) : column60_0Expr 5 i k = column60_0_r5 i k := by
  fin_cases i
  · exact column60_0_r5_0_eq k
  · exact column60_0_r5_1_eq k
  · exact column60_0_r5_2_eq k
  · exact column60_0_r5_3_eq k
  · exact column60_0_r5_4_eq k
  · exact column60_0_r5_5_eq k
  · exact column60_0_r5_6_eq k
  · exact column60_0_r5_7_eq k
  · exact column60_0_r5_8_eq k
  · exact column60_0_r5_9_eq k
  · exact column60_0_r5_10_eq k
  · exact column60_0_r5_11_eq k
  · exact column60_0_r5_12_eq k
  · exact column60_0_r5_13_eq k
  · exact column60_0_r5_14_eq k
  · exact column60_0_r5_15_eq k
lemma column60_0_eq (j : Fin 6) (i k : Fin 16) : column60_0Expr j i k = column60_0 j i k := by
  fin_cases j
  · exact column60_0_r0_eq i k
  · exact column60_0_r1_eq i k
  · exact column60_0_r2_eq i k
  · exact column60_0_r3_eq i k
  · exact column60_0_r4_eq i k
  · exact column60_0_r5_eq i k
lemma column60_0_contains_g_oai (j : Fin 6) (i k : Fin 16) :
    (column60_0 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*basisFunction false 60 j.val (quadraturePoint j.val (16*i.val+k.val))) := by
  rw [← column60_0_eq,basisFunction_wave_g,← mul_assoc]
  unfold column60_0Expr
  apply CBox.contains_mul_g
  · rw [← waveAmplitude_mod false 60 j.val (quadraturePoint j.val (16*i.val+k.val))]
    exact amp0_0_contains j i k
  · exact power60_contains j i k
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.column60_0_contains_g_oai := @OAI.SharpPlanar.CachedData.column60_0_contains_g_oai
