-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density1_r1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T18:49:56.092802+00:00
-- url     : https://prove2.me/submissions/3da71d63-da44-4cc5-bb17-49c52130c33e

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_17.hex_24.Def_OAIQ098G401
import Theorems.hex_96.hex_48.Thm_OAI_SharpPlanar_CachedData_density1_r1_10_eq_g
import Theorems.hex_80.hex_db.Thm_OAI_SharpPlanar_CachedData_density1_r1_11_eq_g
import Theorems.hex_ee.hex_71.Thm_OAI_SharpPlanar_CachedData_density1_r1_12_eq_g
import Theorems.hex_e2.hex_38.Thm_OAI_SharpPlanar_CachedData_density1_r1_13_eq_g
import Theorems.hex_28.hex_4a.Thm_OAI_SharpPlanar_CachedData_density1_r1_14_eq_g
import Theorems.hex_aa.hex_18.Thm_OAI_SharpPlanar_CachedData_density1_r1_15_eq_g
import Theorems.hex_ad.hex_eb.Thm_OAI_SharpPlanar_CachedData_density1_r1_1_eq_g
import Theorems.hex_dd.hex_7c.Thm_OAI_SharpPlanar_CachedData_density1_r1_2_eq_g
import Theorems.hex_fe.hex_63.Thm_OAI_SharpPlanar_CachedData_density1_r1_3_eq_g
import Theorems.hex_af.hex_5e.Thm_OAI_SharpPlanar_CachedData_density1_r1_4_eq_g
import Theorems.hex_ac.hex_f0.Thm_OAI_SharpPlanar_CachedData_density1_r1_5_eq_g
import Theorems.hex_8d.hex_60.Thm_OAI_SharpPlanar_CachedData_density1_r1_6_eq_g
import Theorems.hex_dc.hex_9d.Thm_OAI_SharpPlanar_CachedData_density1_r1_7_eq_g
import Theorems.hex_c6.hex_d7.Thm_OAI_SharpPlanar_CachedData_density1_r1_8_eq_g
import Theorems.hex_41.hex_ca.Thm_OAI_SharpPlanar_CachedData_density1_r1_9_eq_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity1Panel1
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
open IntegerIntervals IntegerBasis IntegerGrid
lemma density1_r1_0_eq : ∀ k : Fin 16, density1Expr 1 0 k = density1_r1_0 k := by decide +kernel
lemma density1_r1_eq_g_oai (i k : Fin 16) : density1Expr 1 i k = density1_r1 i k := by
  fin_cases i
  · exact density1_r1_0_eq k
  · exact density1_r1_1_eq_g k
  · exact density1_r1_2_eq_g k
  · exact density1_r1_3_eq_g k
  · exact density1_r1_4_eq_g k
  · exact density1_r1_5_eq_g k
  · exact density1_r1_6_eq_g k
  · exact density1_r1_7_eq_g k
  · exact density1_r1_8_eq_g k
  · exact density1_r1_9_eq_g k
  · exact density1_r1_10_eq_g k
  · exact density1_r1_11_eq_g k
  · exact density1_r1_12_eq_g k
  · exact density1_r1_13_eq_g k
  · exact density1_r1_14_eq_g k
  · exact density1_r1_15_eq_g k
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density1_r1_eq_g_oai := @OAI.SharpPlanar.CachedData.density1_r1_eq_g_oai
