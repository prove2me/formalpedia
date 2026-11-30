-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E2.ann_le_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:12:03.419752+00:00
-- url     : https://prove2.me/submissions/c4b383ee-b7b3-4253-b56c-232d8d19e871

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder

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
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E2
theorem _root_.solution (F : GMod B R k) (s : R) (d : Deg k) : F.Ann ≤ (F.ann s d).Ann := by
  intro r hr
  refine Module.mem_annihilator.2 (fun y => ?_)
  exact Subtype.ext (Module.mem_annihilator.1 hr y.1)
end Formalism.MainNotions.V.Pf.V2.Calc.E2
