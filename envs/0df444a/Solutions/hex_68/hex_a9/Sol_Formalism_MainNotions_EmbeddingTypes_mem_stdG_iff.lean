-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.mem_stdG_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:46:16.058582+00:00
-- url     : https://prove2.me/submissions/397336d5-eadb-47d2-8ced-146b6e6695a1

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] (k : ℕ) (v : Fin k → LL) :
    v ∈ stdG O LL k ↔ ∀ j, v j ∈ Set.range (algebraMap O LL) := by
  unfold stdG
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩ j
    exact ⟨x j, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩
end Formalism.MainNotions.EmbeddingTypes
