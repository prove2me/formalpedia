-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.chi_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:03:54.307875+00:00
-- url     : https://prove2.me/submissions/98f3085f-923e-466b-9bca-b5b0490d09c6

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift
import Theorems.hex_d5.hex_f8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_quot_shift
import Theorems.hex_03.hex_45.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_ann_shift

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (ts : List (Deg k × R)) : ∀ (F : GMod B R k) (d m : Deg k),
    chi ts (F.shift d) m = chi ts F (m - d) := by
  induction ts with
  | nil => intro F d m; rfl
  | cons p ts ih =>
    obtain ⟨d', s⟩ := p
    intro F d m
    simp only [chi]
    rw [GMod.quot_shift, GMod.ann_shift, ih, ih]
end Formalism.MainNotions.V.Pf.V2.Calc
