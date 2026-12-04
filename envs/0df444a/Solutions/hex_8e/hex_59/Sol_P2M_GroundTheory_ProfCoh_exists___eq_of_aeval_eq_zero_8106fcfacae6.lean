-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_exists___eq_of_aeval_eq_zero_8106fcfacae6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:56.412646+00:00
-- url     : https://prove2.me/submissions/eb62e591-d1d3-4834-b7e0-aaa758c03de9

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map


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
theorem _root_.solution {g : K.1[X]} (hg : g ≠ 0)
    {β : AlgebraicClosure (v.adicCompletion K.1)} (hβ : aeval β g = 0) : ∃ r : ℚ̄, ι r = β := by
  have hs : (g.map (algebraMap K.1 ℚ̄)).Splits := IsAlgClosed.splits _
  have hne : g.map (algebraMap K.1 ℚ̄) ≠ 0 := Polynomial.map_ne_zero hg
  have hroot : ((g.map (algebraMap K.1 ℚ̄)).map (ι : ℚ̄ →+* _)).IsRoot β := by
    rw [Polynomial.map_map, AlgHom.comp_algebraMap, IsRoot.def, eval_map, ← aeval_def]
    exact hβ
  obtain ⟨r, hr⟩ := hs.mem_range_of_isRoot hne hroot
  exact ⟨r, hr⟩
end GroundTheory.ProfCoh
