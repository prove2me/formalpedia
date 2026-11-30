-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.admissible_mono_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:06:06.167688+00:00
-- url     : https://prove2.me/submissions/23fb4ea7-8cd7-462d-8280-0d658ac5742c

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule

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
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution [IsLocalRing B] {ts : List (Deg k × R)} {J J' : Ideal R} (h : J ≤ J')
    (hA : admitted 𝒜 ts J) : admitted 𝒜 ts J' := by
  obtain ⟨N, hN⟩ := hA
  exact ⟨N, hN.trans (sup_le_sup_right h _)⟩
end Formalism.MainNotions.V.Pf.V2.Calc.E4
