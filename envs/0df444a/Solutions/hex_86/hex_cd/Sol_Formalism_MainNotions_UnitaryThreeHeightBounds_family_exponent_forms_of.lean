-- Prove2me | solution 1 for Formalism.MainNotions.UnitaryThreeHeightBounds.family_exponent_forms_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:58:43.738008+00:00
-- url     : https://prove2.me/submissions/a10c7f3c-c112-40ca-bcfd-5ee57d7486db

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (VF : ∀ x (i : Fm.Ix x), VData (Fm.D x i))
namespace Formalism.MainNotions.UnitaryThreeHeightBounds
theorem _root_.solution (X : SymSp) (β cP cD : ℝ) (aD : ℕ) (C₁ C₂ : ℝ)
    (h : ∀ x (i : Fm.Ix x), ExponentFormsStatement (Fm.D x i) (VF x i) X β cP cD aD C₁ C₂) :
    FamilyExponentFormsStatement Fm VF X β cP cD aD C₁ C₂ := by
  rintro ⟨a, hL⟩ ⟨b, hA⟩
  exact ⟨max a b, fun x hx i => h x i (hL x (le_trans (le_max_left a b) hx) i)
    (hA x (le_trans (le_max_right a b) hx) i)⟩
end Formalism.MainNotions.UnitaryThreeHeightBounds
