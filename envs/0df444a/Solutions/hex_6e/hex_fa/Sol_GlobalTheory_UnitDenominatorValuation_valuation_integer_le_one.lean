-- Prove2me | solution 1 for GlobalTheory.UnitDenominatorValuation.valuation_integer_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:44:07.831122+00:00
-- url     : https://prove2.me/submissions/e1c9ad6c-5da8-46e5-9a66-b988e4387c59

import Mathlib
import Definitions.hex_f7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationIntegerLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.UnitDenominatorValuation
open NumberField
open scoped nonZeroDivisors
namespace GlobalTheory.UnitDenominatorValuation
theorem _root_.solution {E : Type u_1} {Ω : Type u_2} [Field E] [NumberField E]
    [Field Ω] (ι : E →+* Ω) (A : ValuationSubring Ω) (a : 𝓞 E) :
    A.valuation (ι (a : E)) ≤ 1 := by

  have hZ : IsIntegral ℤ (ι (a : E)) := (NumberField.RingOfIntegers.isIntegral_coe a).map ι.toIntAlgHom
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hZ.tower_top (A := A))
  rw [← hy]
  exact A.valuation_le_one y
end GlobalTheory.UnitDenominatorValuation
