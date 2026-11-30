-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density1_r0_10_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T17:48:10.008209+00:00
-- url     : https://prove2.me/submissions/2fa17698-fffa-4021-a76d-d00e0ac1c0fc

import Mathlib
import Definitions.hex_15.hex_98.Def_OAIQ098G393
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity1Panel0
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
lemma density1_r0_10_eq_g_oai : ∀ k : Fin 16, density1Expr 0 10 k = density1_r0_10 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density1_r0_10_eq_g_oai := @OAI.SharpPlanar.CachedData.density1_r0_10_eq_g_oai
