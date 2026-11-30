-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.isPrime_of_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:11:55.74315+00:00
-- url     : https://prove2.me/submissions/195f3d8a-425e-4c9e-8b36-00683f00717e

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev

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
open DirectSum
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {ι B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [dec : DecidableEq ι]
    (𝒜 : ι → Submodule B R) [GradedRing 𝒜] {I : Ideal R} (hI : I.IsHomogeneous 𝒜)
    (hne : I ≠ ⊤)
    (h : ∀ {x y : R}, SetLike.IsHomogeneousElem 𝒜 x → SetLike.IsHomogeneousElem 𝒜 y →
      x * y ∈ I → x ∈ I ∨ y ∈ I) : I.IsPrime := by
  obtain rfl : dec = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact hI.isPrime_of_homogeneous_mem_or_mem hne h
end Formalism.MainNotions.V.Pf.V2.Calc
