-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.quotMap_g_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:09:42.324547+00:00
-- url     : https://prove2.me/submissions/3db41159-03e4-4af8-89ae-5eacd5150a5e

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution : Function.Surjective (quotMap S.g s) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := S.surj x
  exact ⟨(LinearMap.range (LinearMap.lsmul R F.M s)).mkQ y, rfl⟩
end Formalism.MainNotions.V.Pf.V2.Calc.E1
