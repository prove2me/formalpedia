-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.poly_of_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:17.033893+00:00
-- url     : https://prove2.me/submissions/748ba967-3a95-414b-a173-c97a130ce9c6

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
import Theorems.hex_be.hex_81.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_coeff_poly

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
theorem _root_.solution {D : ℕ} {p : Polynomial O} (hp : p.degree < D) :
    poly (fun i : Fin D => p.coeff i) = p := by
  ext n
  rw [coeff_poly]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hp (by exact_mod_cast (not_lt.mp h)))).symm
end Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
