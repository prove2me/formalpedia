-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density0_r5_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T17:48:08.338553+00:00
-- url     : https://prove2.me/submissions/a3fa6e9d-111c-4c64-b9e3-fd0aedd81e5a

import Mathlib
import Definitions.hex_40.hex_84.Def_OAIQ098G391
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity0Panel5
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
lemma density0_r5_13_eq_g_oai : ∀ k : Fin 16, density0Expr 5 13 k = density0_r5_13 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density0_r5_13_eq_g_oai := @OAI.SharpPlanar.CachedData.density0_r5_13_eq_g_oai
