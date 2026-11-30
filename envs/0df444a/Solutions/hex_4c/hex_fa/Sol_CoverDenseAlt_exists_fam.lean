-- Prove2me | solution 1 for CoverDenseAlt.exists_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:15.017621+00:00
-- url     : https://prove2.me/submissions/11ae2c21-f018-45e2-b1db-67733bae6529

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
namespace CoverDenseAlt
theorem _root_.solution (E : HermitianBundle.{0} K) (F : Submodule (𝓞 K) E.carrier) :
    ∃ s : Fin (E.rank F) → E.carrier, LinearIndependent (𝓞 K) s ∧ ∀ i, s i ∈ F := by
  obtain ⟨f, hf⟩ := E.exists_linearIndependent_rank F
  exact ⟨fun i => (f i : E.carrier), hf.map' F.subtype F.ker_subtype, fun i => (f i).2⟩
end CoverDenseAlt
