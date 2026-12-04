-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_completionEmbedding_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:08:49.438196+00:00
-- url     : https://prove2.me/submissions/67688452-967b-4a6a-be6f-66c276451bc5

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_32.hex_be.Thm_GroundTheory_ProfCoh_completionEmbedding_completionMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
attribute [local instance] nontriviallyNormedFieldAdicCompletion
namespace GroundTheory.ProfCoh
theorem _root_.solution {p q : GLevel K} (h : p ≤ q)
    (y : (placeOfEmbedding ι p.1).1.adicCompletion p.1.1) :
    ∃ z : (placeOfEmbedding ι q.1).1.adicCompletion q.1.1,
      completionEmbedding ι q.1 z = completionEmbedding ι p.1 y := by
  have : Fact (p.1 ≤ q.1) := ⟨h⟩
  exact ⟨_, completionEmbedding_completionMap ι y⟩
end GroundTheory.ProfCoh
