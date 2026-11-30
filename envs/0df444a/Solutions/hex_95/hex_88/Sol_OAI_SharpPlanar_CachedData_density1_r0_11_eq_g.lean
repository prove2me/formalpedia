-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density1_r0_11_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T17:48:11.9432+00:00
-- url     : https://prove2.me/submissions/2038beca-79cf-4fdf-96ae-03063dcd26e6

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
lemma density1_r0_11_eq_g_oai : ∀ k : Fin 16, density1Expr 0 11 k = density1_r0_11 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density1_r0_11_eq_g_oai := @OAI.SharpPlanar.CachedData.density1_r0_11_eq_g_oai
