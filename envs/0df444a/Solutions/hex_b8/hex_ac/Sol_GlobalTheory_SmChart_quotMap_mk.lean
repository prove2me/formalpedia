-- Prove2me | solution 1 for GlobalTheory.SmChart.quotMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:27:48.895375+00:00
-- url     : https://prove2.me/submissions/c00bbc89-aa72-42cc-a473-141818a3473c

import Mathlib
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsStrictlySemistableIff
import Definitions.hex_c4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictlySemistableChartAtOfSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.SmChart
open MvPolynomial
namespace GlobalTheory.SmChart
theorem _root_.solution {O : Type} [CommRing O] (ϖ : O) (n : ℕ) (a : MvPolynomial (Fin (n + 1)) O) :
    quotMap ϖ n (Ideal.Quotient.mk _ a) = aeval (subst ϖ n) a := rfl
end GlobalTheory.SmChart
