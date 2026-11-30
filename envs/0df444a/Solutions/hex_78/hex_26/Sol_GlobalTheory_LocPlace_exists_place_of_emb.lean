-- Prove2me | solution 1 for GlobalTheory.LocPlace.exists_place_of_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:50:37.815211+00:00
-- url     : https://prove2.me/submissions/29a0a303-061f-4317-813c-ba8a0f6d7b54

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_41.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbedding
import Theorems.hex_d3.hex_d1.Thm_GlobalTheory_LocPlace_ballIdeal_isPrime
import Theorems.hex_10.hex_7b.Thm_GlobalTheory_LocPlace_natCast_mem_ballIdeal
import Theorems.hex_9d.hex_14.Thm_GlobalTheory_LocPlace_ballIdeal_ne_bot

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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E]
    (c : E →+* PadicAlgCl l), ∃ v : HeightOneSpectrum (𝓞 E), v ∈ placesOver E l ∧
      ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1 := by
  intro l _ E _ _ c
  refine ⟨⟨ballIdeal l E c, ballIdeal_isPrime l E c, ballIdeal_ne_bot l E c⟩, ?_, fun x => Iff.rfl⟩
  exact natCast_mem_ballIdeal l E c
end GlobalTheory.LocPlace
