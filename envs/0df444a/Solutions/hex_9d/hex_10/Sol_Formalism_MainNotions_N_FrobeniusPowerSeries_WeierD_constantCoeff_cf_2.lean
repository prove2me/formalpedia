-- Prove2me | solution 2 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.constantCoeff_cf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:04.841842+00:00
-- url     : https://prove2.me/submissions/b9d5fda2-3779-45fa-8504-e9ed89a58c3a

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
variable {g : O⟦X⟧} (hg : g.map (IsLocalRing.residue O) ≠ 0)
include hg
omit hg
theorem solution (f : O⟦X⟧) (i : ℕ) : constantCoeff (cf g f i) = (f %ʷ g).coeff i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
