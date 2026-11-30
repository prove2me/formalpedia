-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.transStep_r2_12_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-06T01:06:14.342199+00:00
-- url     : https://prove2.me/submissions/5362b4fa-0927-44aa-81e8-8b06d3951623

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TransformedPowers10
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
lemma transStep_r2_12_eq_e_oai : ∀ k : Fin 16, transStepExpr 2 12 k = transStep_r2_12 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.transStep_r2_12_eq_e_oai := @OAI.SharpPlanar.CachedData.transStep_r2_12_eq_e_oai
