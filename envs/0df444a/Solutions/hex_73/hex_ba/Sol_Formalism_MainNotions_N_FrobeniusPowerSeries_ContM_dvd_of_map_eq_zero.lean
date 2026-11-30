-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_dvd_of_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:42:54.964359+00:00
-- url     : https://prove2.me/submissions/5f86188c-19d3-495a-92a5-de72d467d8aa

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_cf.hex_4f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_dvd_iff_residue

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
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {a : O⟦X⟧}
    (ha : a.map (IsLocalRing.residue O) = 0) : C ϖ ∣ a := by
  have hc : ∀ n, ϖ ∣ coeff n a := fun n => by
    rw [ContM_dvd_iff_residue hϖ]
    have h := congrArg (coeff n) ha
    rwa [coeff_map, map_zero] at h
  choose b hb using hc
  refine ⟨PowerSeries.mk b, ?_⟩
  ext n
  rw [coeff_C_mul, coeff_mk, hb n]
end Formalism.MainNotions.N.FrobeniusPowerSeries
