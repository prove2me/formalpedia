-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density0_r3_10_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T18:37:44.767556+00:00
-- url     : https://prove2.me/submissions/47e7df58-9fe0-4d25-9087-2580633df8fa

import Mathlib
import Definitions.hex_ea.hex_e4.Def_OAIQ098G389
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity0Panel3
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
lemma density0_r3_10_eq_g_oai : ∀ k : Fin 16, density0Expr 3 10 k = density0_r3_10 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density0_r3_10_eq_g_oai := @OAI.SharpPlanar.CachedData.density0_r3_10_eq_g_oai
