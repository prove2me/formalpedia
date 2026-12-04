-- Prove2me | solution 1 for GlobalTheory.IntegralFractionLift.mem_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:08:56.413506+00:00
-- url     : https://prove2.me/submissions/a44248e0-bc4f-4aac-b43c-041ffcdec6a1

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)
namespace GlobalTheory.IntegralFractionLift
theorem _root_.solution (b : integralClosure (below L V) Ω) : b ∈ centre L V ↔ V.valuation (b : Ω) < 1 := by
  rw [centre, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl
end GlobalTheory.IntegralFractionLift
