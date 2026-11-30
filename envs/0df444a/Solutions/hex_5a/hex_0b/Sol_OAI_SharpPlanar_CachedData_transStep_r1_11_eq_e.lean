-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.transStep_r1_11_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-06T00:57:48.305605+00:00
-- url     : https://prove2.me/submissions/d6406506-40ba-489c-a092-07900b13bf96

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
lemma transStep_r1_11_eq_e_oai : ∀ k : Fin 16, transStepExpr 1 11 k = transStep_r1_11 k := by decide +kernel
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.transStep_r1_11_eq_e_oai := @OAI.SharpPlanar.CachedData.transStep_r1_11_eq_e_oai
