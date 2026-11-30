-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.chi_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:09:42.320023+00:00
-- url     : https://prove2.me/submissions/05d7452b-ce94-484f-9f58-7e7470b52848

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
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution (ts : List (Deg k × R)) :
    ∀ (F : GMod B R k), Subsingleton F.M → ∀ m, chi ts F m = 0 := by
  induction ts with
  | nil =>
    intro F hF m
    simp only [chi]
    rw [Module.length_eq_zero]
    rfl
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F hF m
    simp only [chi]
    have h1 : Subsingleton (F.quot s).M :=
      inferInstanceAs (Subsingleton (F.M ⧸ LinearMap.range (LinearMap.lsmul R F.M s)))
    have h2 : Subsingleton (F.ann s d).M :=
      inferInstanceAs (Subsingleton (LinearMap.ker (LinearMap.lsmul R F.M s)))
    rw [ih _ h1, ih _ h2, sub_zero]
end Formalism.MainNotions.V.Pf.V2.Calc.E1
