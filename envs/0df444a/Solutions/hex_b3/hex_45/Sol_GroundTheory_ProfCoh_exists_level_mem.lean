-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_level_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:09:21.721272+00:00
-- url     : https://prove2.me/submissions/9c4990e5-5ced-4412-b93b-2d573e17657e

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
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
theorem _root_.solution (r : ℚ̄) : ∃ p : GLevel K, r ∈ p.1.1 := by
  have : FiniteDimensional ℚ ℚ⟮r⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
  obtain ⟨p, hp⟩ := GLevel.exists_le (K := K) ⟨ℚ⟮r⟯, this⟩
  exact ⟨p, (show ℚ⟮r⟯ ≤ p.1.1 from hp) (mem_adjoin_simple_self ℚ r)⟩
end GroundTheory.ProfCoh
