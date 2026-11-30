-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.coeff_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:00:34.7278+00:00
-- url     : https://prove2.me/submissions/c4b8b3ff-30f0-48b7-9826-6275de7da219

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero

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
theorem _root_.solution {D : ℕ} (a : Fin D → O) (n : ℕ) :
    (poly a).coeff n = if h : n < D then a ⟨n, h⟩ else 0 := by
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => if_neg (fun e => hj (Fin.ext e.symm)))
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
end Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
