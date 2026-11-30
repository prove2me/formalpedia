-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.genPiece_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:09:40.668877+00:00
-- url     : https://prove2.me/submissions/7c3f3c0f-e7ba-43bb-8671-e93389eb8bb9

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {F : GMod B R k} {T : Finset F.M} {dg : F.M → Deg k} {m : Deg k}
    {W : Submodule B F.M} (h : ∀ x ∈ T, ∀ a ∈ 𝒜 (m - dg x), a • x ∈ W) :
    genPiece 𝒜 F T dg m ≤ W := by
  refine iSup₂_le fun x hx => ?_
  rw [Submodule.map_le_iff_le_comap]
  intro a ha
  exact h x hx a ha
end Formalism.MainNotions.V.Pf.V2.Calc
