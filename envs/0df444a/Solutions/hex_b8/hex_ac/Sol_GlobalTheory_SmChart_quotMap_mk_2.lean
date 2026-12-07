-- Prove2me | solution 2 for GlobalTheory.SmChart.quotMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:13.184954+00:00
-- url     : https://prove2.me/submissions/6caff11c-f472-4d12-9888-95394d36e980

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
theorem solution {O : Type} [CommRing O] (ϖ : O) (n : ℕ) (a : MvPolynomial (Fin (n + 1)) O) :
    quotMap ϖ n (Ideal.Quotient.mk _ a) = aeval (subst ϖ n) a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
