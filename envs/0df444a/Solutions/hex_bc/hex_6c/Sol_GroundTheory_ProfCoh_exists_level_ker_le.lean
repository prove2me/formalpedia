-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_level_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:59:29.799849+00:00
-- url     : https://prove2.me/submissions/ef64a8ba-9b6f-47d2-8149-50696caf3978

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_87.hex_7e.Thm_GroundTheory_ProfCoh_exists_level_le_fieldRange
import Theorems.hex_cb.hex_58.Thm_GroundTheory_ProfCoh_apply_completionEmbedding_of_localDecompHom_eq_one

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
theorem _root_.solution {U : Set Gal(AlgebraicClosure (v.adicCompletion K.1)/v.adicCompletion K.1)}
    (hU : U ∈ nhds 1) : ∃ p : GLevel K, ∀ σ, localDecompHom ι p.1 σ = 1 → σ ∈ U := by
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  obtain ⟨p, hp⟩ := exists_level_le_fieldRange ι E
  refine ⟨p, fun σ hσ ↦ hEU ((IntermediateField.mem_fixingSubgroup_iff E σ).2 fun x hx ↦ ?_)⟩
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 (hp hx)
  exact apply_completionEmbedding_of_localDecompHom_eq_one ι p.1 hσ y
end GroundTheory.ProfCoh
