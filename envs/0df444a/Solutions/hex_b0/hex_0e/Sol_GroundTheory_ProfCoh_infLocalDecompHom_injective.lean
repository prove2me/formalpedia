-- Prove2me | solution 1 for GroundTheory.ProfCoh.infLocalDecompHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:45.913994+00:00
-- url     : https://prove2.me/submissions/8bbaee10-8421-4d36-80f7-ec819d17b440

import Mathlib
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange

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
open NumberField GroundTheory.Global FiniteSubfield
open scoped NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hF : Function.Surjective (infCompletionEmbedding ι F)) :
    Function.Injective (infLocalDecompHom ι F) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  apply AlgEquiv.ext
  intro α
  obtain ⟨y, rfl⟩ := hF α
  have h1 := infCompletionEmbedding_smul ι F σ y
  have h2 : infLocalDecompHom ι F σ • y = y := by
    rw [hσ]
    exact one_smul _ y
  rw [h2] at h1
  exact h1.symm
end GroundTheory.ProfCoh
