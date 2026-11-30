-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.add_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:43:45.935137+00:00
-- url     : https://prove2.me/submissions/f278f795-c11c-48f9-82ac-9e32cc95a25f

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Theorems.hex_e4.hex_dd.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_isHomSub_ker
import Theorems.hex_dd.hex_d1.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_isHomSub_range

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
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution {k : ℕ} (X : HidaSetting k) (hGr : RuleGr) (ts : List (Deg k × X.R))
    (ih : ∀ F' F F'' : X.Mod, F'.IsGr X.𝒜 → F.IsGr X.𝒜 → F''.IsGr X.𝒜 → SES F' F F'' →
      admitted X.𝒜 ts F.Ann → ∀ᶠ m in atTop, chi ts F m = chi ts F' m + chi ts F'' m)
    {G H : X.Mod} (hG : G.IsGr X.𝒜) (hH : H.IsGr X.𝒜) (φ : G.M →ₗ[X.R] H.M)
    (hφ : ∀ m, ∀ x ∈ G.gr m, φ x ∈ H.gr m) (hA : admitted X.𝒜 ts G.Ann) :
    ∀ᶠ m in atTop, chi ts G m =
      chi ts (G.sub (LinearMap.ker φ)) m + chi ts (H.sub (LinearMap.range φ)) m :=
  ih _ _ _ ((hGr k X G hG).1 _ (isHomSub_ker hG.internal hH.internal φ hφ)).1 hG
    ((hGr k X H hH).1 _ (isHomSub_range hG.internal hH.internal φ hφ)).1
    (sesHom hG.internal hH.internal φ hφ) hA
end Formalism.MainNotions.V.Pf.V2.Calc.E1
