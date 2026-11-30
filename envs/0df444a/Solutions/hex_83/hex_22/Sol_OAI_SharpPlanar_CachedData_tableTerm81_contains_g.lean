-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.tableTerm81_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T19:19:04.630247+00:00
-- url     : https://prove2.me/submissions/3bd03226-fde2-4d73-8b8e-170161ae20e1

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Theorems.hex_1e.hex_8e.Thm_OAI_SharpPlanar_CachedData_column81_0_contains_g
import Theorems.hex_2b.hex_17.Thm_OAI_SharpPlanar_CachedData_column81_1_contains_g
import Theorems.hex_6d.hex_24.Thm_OAI_SharpPlanar_scaled_table_basis_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensityExpr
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
lemma tableTerm81_contains_g_oai (a d : Bool) (j : Fin 6) (i k : Fin 16) :
    (tableTerm a d 81 j i k).Contains (((if d then (tableD a 81:ℝ) else (tableC a 81:ℝ)):ℂ)*((fejerWeight (16*i.val+k.val):ℂ)*basisFunction d 81 j.val (quadraturePoint j.val (16*i.val+k.val)))) := by
  cases d
  · exact scaled_table_basis_g (column81_0_contains_g j i k) a
  · exact scaled_table_basis_g (column81_1_contains_g j i k) a
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.tableTerm81_contains_g_oai := @OAI.SharpPlanar.CachedData.tableTerm81_contains_g_oai
