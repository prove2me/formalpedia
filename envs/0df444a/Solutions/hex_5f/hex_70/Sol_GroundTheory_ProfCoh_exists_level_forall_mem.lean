-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_level_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:36.100848+00:00
-- url     : https://prove2.me/submissions/9cea4133-0380-4c89-9cd1-88879808787c

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_c5.hex_4b.Thm_GroundTheory_ProfCoh_exists_level_completionEmbedding_eq
import Theorems.hex_4d.hex_6e.Thm_GroundTheory_ProfCoh_exists_completionEmbedding_eq_of_le
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_2c.hex_f1.Thm_GroundTheory_ProfCoh_GLevel_exists_le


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
theorem _root_.solution (S : Finset (AlgebraicClosure (v.adicCompletion K.1))) :
    ∃ p : GLevel K, ∀ α ∈ S, ∃ y : (placeOfEmbedding ι p.1).1.adicCompletion p.1.1,
      completionEmbedding ι p.1 y = α := by
  classical
  choose lev y hy using fun α ↦ exists_level_completionEmbedding_eq ι α
  obtain ⟨p, hp⟩ := Finset.exists_le (S.image lev)
  refine ⟨p, fun α hα ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_completionEmbedding_eq_of_le ι (hp _ (Finset.mem_image_of_mem _ hα))
    (y α)
  exact ⟨z, hz.trans (hy α)⟩
end GroundTheory.ProfCoh
