-- Prove2me | solution 1 for GroundTheory.ProfCoh.infCompletionEmbedding_completionMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:44.623277+00:00
-- url     : https://prove2.me/submissions/ce16e542-bac1-4e19-a351-15801633f6f8

import Mathlib
import Definitions.hex_84.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfDefs
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver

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
open NumberField GroundTheory.Global FiniteSubfield NumberField.InfinitePlace.Completion
open scoped NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
  {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (a : (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion) :
    infCompletionEmbedding ι E (NumberField.LiesOver.completionMap
      (v := (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1))
      (w := (infPlaceOfEmbedding ι E : NumberField.InfinitePlace E.1)) a) =
      infCompletionEmbedding ι F a := by
  have : infCompletionEmbeddingBelow ι F E (infPlaceOfEmbedding ι F) = infCompletionEmbedding ι F :=
    algHom_ext_infCompletion F fun x ↦ by
      rw [infCompletionEmbeddingBelow_algebraMap, infCompletionEmbedding_algebraMap]
  exact DFunLike.congr_fun this a
end GroundTheory.ProfCoh
