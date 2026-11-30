-- Prove2me | solution 1 for GlobalTheory.LocPlace.mem_ballIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:10:49.200988+00:00
-- url     : https://prove2.me/submissions/092b9baf-4635-4c54-a4e9-2260442f0a96

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_41.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LocPlace
namespace GlobalTheory.LocPlace
theorem _root_.solution (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E]
    (c : E →+* PadicAlgCl l) (x : 𝓞 E) : x ∈ ballIdeal l E c ↔ ‖c (x : E)‖ < 1 := Iff.rfl
end GlobalTheory.LocPlace
