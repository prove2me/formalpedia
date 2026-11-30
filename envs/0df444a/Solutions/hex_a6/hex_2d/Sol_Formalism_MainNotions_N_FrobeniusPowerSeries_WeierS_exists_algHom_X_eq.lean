-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS.exists_algHom_X_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:00:46.436738+00:00
-- url     : https://prove2.me/submissions/0202c643-e020-4399-8c98-2c667401a739

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Theorems.hex_6d.hex_01.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierS_subst_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
open PowerSeries
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {g : O⟦X⟧}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
theorem _root_.solution (hg : constantCoeff g ∈ IsLocalRing.maximalIdeal O) :
    ∃ h : O⟦X⟧ →ₐ[O] O⟦X⟧, h X = g := ⟨substAlgHom hg, subst_X hg⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
