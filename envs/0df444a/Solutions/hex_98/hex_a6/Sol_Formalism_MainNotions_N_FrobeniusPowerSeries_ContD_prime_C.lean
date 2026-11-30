-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.prime_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:40.383038+00:00
-- url     : https://prove2.me/submissions/e16cb2d4-04ba-4231-b42e-2f19eb397c39

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_de.hex_9c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_dvd_iff_map_eq_zero
import Theorems.hex_cc.hex_8d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_C_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ContD
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) : Prime (C ϖ : O⟦X⟧) := by
  refine ⟨ContD.C_ne_zero hϖ, fun hu => hϖ.not_isUnit ?_, fun a b hab => ?_⟩
  · simpa using hu.map (constantCoeff (R := O))
  · rw [ContD.dvd_iff_map_eq_zero hϖ, map_mul, mul_eq_zero] at hab
    rcases hab with h | h
    · exact Or.inl ((ContD.dvd_iff_map_eq_zero hϖ a).2 h)
    · exact Or.inr ((ContD.dvd_iff_map_eq_zero hϖ b).2 h)
end ContD
end Formalism.MainNotions.N.FrobeniusPowerSeries
