-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.Cont.residue_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:28:03.248698+00:00
-- url     : https://prove2.me/submissions/a4e94ab8-b2ee-4170-83e3-eec20c68a9b9

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle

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
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Cont
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) : IsLocalRing.residue O ϖ = 0 := by
  exact (IsLocalRing.residue_eq_zero_iff ϖ).2 hϖ.not_isUnit
end Cont
end Formalism.MainNotions.N.FrobeniusPowerSeries
