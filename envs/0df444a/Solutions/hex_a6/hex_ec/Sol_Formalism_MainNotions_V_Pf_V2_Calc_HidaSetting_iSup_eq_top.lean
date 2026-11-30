-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.HidaSetting.iSup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:07:30.9147+00:00
-- url     : https://prove2.me/submissions/7d709096-fce4-4ec1-b707-c0362c0cb2e2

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
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace HidaSetting
theorem _root_.solution {k : ℕ} (X : HidaSetting k) : ⨆ d, X.𝒜 d = ⊤ :=
  (DirectSum.Decomposition.isInternal X.𝒜).submodule_iSup_eq_top
end HidaSetting
end Formalism.MainNotions.V.Pf.V2.Calc
