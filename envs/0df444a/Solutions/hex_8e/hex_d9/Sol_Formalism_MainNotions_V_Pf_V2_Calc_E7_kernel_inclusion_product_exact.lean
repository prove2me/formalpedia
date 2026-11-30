-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.kernel_inclusion_product_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:09:29.689713+00:00
-- url     : https://prove2.me/submissions/26360f38-73d5-4eef-97a7-80a832df9c59

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (s s' : R) (d d' : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution : Function.Exact (phi1 F s s' d d') (phi2 F s s' d d') := by
  intro y
  constructor
  · intro h
    have h' : s' • y.1 = 0 := congrArg Subtype.val h
    exact ⟨⟨y.1, h'⟩, Subtype.ext rfl⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext x.2
end Formalism.MainNotions.V.Pf.V2.Calc.E7
