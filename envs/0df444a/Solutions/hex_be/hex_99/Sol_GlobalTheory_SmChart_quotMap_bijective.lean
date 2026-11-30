-- Prove2me | solution 1 for GlobalTheory.SmChart.quotMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:37:30.888506+00:00
-- url     : https://prove2.me/submissions/74df65d8-1588-4195-aa17-bde4dd647bb3

import Mathlib
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsStrictlySemistableIff
import Definitions.hex_c4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictlySemistableChartAtOfSmooth
import Theorems.hex_e0.hex_b8.Thm_GlobalTheory_SmChart_quotMap_quotInv
import Theorems.hex_7c.hex_3e.Thm_GlobalTheory_SmChart_quotInv_quotMap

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
theorem _root_.solution {O : Type} [CommRing O] (ϖ : O) (n : ℕ) : Function.Bijective (quotMap ϖ n) :=
  ⟨Function.LeftInverse.injective (g := quotInv ϖ n) (fun a => congr($(quotInv_quotMap ϖ n) a)),
    Function.RightInverse.surjective (g := quotInv ϖ n) (fun a => congr($(quotMap_quotInv ϖ n) a))⟩
end GlobalTheory.SmChart
