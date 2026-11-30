-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_map_C_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:43:02.08469+00:00
-- url     : https://prove2.me/submissions/ab2cf337-6adb-4be8-9f3c-6c2064e1425a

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
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) :
    (C ϖ : O⟦X⟧).map (IsLocalRing.residue O) = 0 := by
  rw [map_C, (ContM_dvd_iff_residue hϖ ϖ).1 dvd_rfl, map_zero]
end Formalism.MainNotions.N.FrobeniusPowerSeries
