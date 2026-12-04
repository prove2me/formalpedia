-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_level_le_fieldRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:24.639543+00:00
-- url     : https://prove2.me/submissions/acaf809d-ddc8-4d9b-a8e9-154ce0688a73

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_5f.hex_70.Thm_GroundTheory_ProfCoh_exists_level_forall_mem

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
theorem _root_.solution (E : IntermediateField (v.adicCompletion K.1)
    (AlgebraicClosure (v.adicCompletion K.1))) [FiniteDimensional (v.adicCompletion K.1) E] :
    ∃ p : GLevel K, E ≤ (completionEmbedding ι p.1).fieldRange := by
  classical
  let b := Module.finBasis (v.adicCompletion K.1) E
  obtain ⟨p, hp⟩ := exists_level_forall_mem ι (Finset.univ.image fun i ↦ (b i : AlgebraicClosure _))
  refine ⟨p, fun x hx ↦ ?_⟩
  have hsum : ∑ i, ((b.repr ⟨x, hx⟩ i • b i : E) : AlgebraicClosure (v.adicCompletion K.1)) = x := by
    rw [← IntermediateField.coe_sum, b.sum_repr]
  rw [← hsum]
  refine IntermediateField.sum_mem _ fun i _ ↦ ?_
  rw [IntermediateField.coe_smul]
  refine IntermediateField.smul_mem _ ?_
  obtain ⟨y, hy⟩ := hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨y, hy⟩
end GroundTheory.ProfCoh
