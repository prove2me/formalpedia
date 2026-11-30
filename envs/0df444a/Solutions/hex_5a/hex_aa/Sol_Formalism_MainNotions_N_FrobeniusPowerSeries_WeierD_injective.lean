-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:39:17.996494+00:00
-- url     : https://prove2.me/submissions/5396fba3-d4dd-4db6-8dbd-7aad1739fd80

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
import Theorems.hex_33.hex_0a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_eq_zero_of_sum_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {g : O⟦X⟧} (hg : g.map (IsLocalRing.residue O) ≠ 0)
include hg
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
theorem _root_.solution (hD : 1 ≤ wd g) (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (hX : h X = g) :
    Function.Injective h := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have := eq_zero_of_sum_eq_zero hg h hX (fun i => if (i : ℕ) = 0 then a else 0) (by
    rw [Finset.sum_eq_single ⟨0, hD⟩ (fun j _ hj => by
      rw [if_neg (fun e => hj (Fin.ext e)), map_zero, mul_zero]) (by simp)]
    simp [ha])
  simpa using congrFun this ⟨0, hD⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
