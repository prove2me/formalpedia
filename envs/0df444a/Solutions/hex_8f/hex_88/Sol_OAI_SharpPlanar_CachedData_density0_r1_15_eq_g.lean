-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density0_r1_15_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T18:20:48.456198+00:00
-- url     : https://prove2.me/submissions/73e84dde-e24f-4db1-9965-edda10273cae

import Mathlib
import Definitions.hex_fc.hex_c9.Def_OAIQ098G387
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity0Panel1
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
lemma density0_r1_15_eq_g_oai : ∀ k : Fin 16, density0Expr 1 15 k = density0_r1_15 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density0_r1_15_eq_g_oai := @OAI.SharpPlanar.CachedData.density0_r1_15_eq_g_oai
