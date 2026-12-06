-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.specialFibreNotInClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:02:58.926722+00:00
-- url     : https://prove2.me/submissions/7c799bd9-f349-442c-900f-656e33229e7e

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_e0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosureOfValuationRing
import Theorems.hex_dd.hex_79.Thm_GlobalTheory_WeilIntegral_specialFibreNotInClosure_of_valuationRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilIntegral
namespace GlobalTheory.WeilIntegral
theorem _root_.solution (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (hv : v.Integers O) : SpecialFibreNotInClosure p O := by
  haveI : IsDomain O := hv.hom_inj.isDomain _
  haveI : ValuationRing O := ValuationRing.of_integers v hv
  exact specialFibreNotInClosure_of_valuationRing p O
end GlobalTheory.WeilIntegral
