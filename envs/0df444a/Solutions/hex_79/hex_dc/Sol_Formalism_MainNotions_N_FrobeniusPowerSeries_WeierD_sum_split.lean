-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.sum_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:12:24.537777+00:00
-- url     : https://prove2.me/submissions/8795f556-7c10-416b-a510-dc1b072d0ec7

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
import Theorems.hex_8d.hex_f5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_coe_poly
import Theorems.hex_fc.hex_20.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_h_C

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
theorem _root_.solution {D : ℕ} (h : O⟦X⟧ →ₐ[O] O⟦X⟧) {g : O⟦X⟧} (hX : h X = g)
    (c : Fin D → O⟦X⟧) :
    ∑ i : Fin D, X ^ (i : ℕ) * h (c i) =
      ((poly fun i => constantCoeff (c i) : Polynomial O) : O⟦X⟧) +
        g * ∑ i : Fin D, X ^ (i : ℕ) * h (mk fun p => coeff (p + 1) (c i)) := by
  rw [coe_poly, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [eq_X_mul_shift_add_const (c i)]
  rw [map_add, map_mul, hX, h_C]
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
