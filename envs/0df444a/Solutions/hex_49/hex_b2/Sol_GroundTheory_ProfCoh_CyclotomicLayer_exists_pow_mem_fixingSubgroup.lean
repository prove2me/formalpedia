-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.exists_pow_mem_fixingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:28.783276+00:00
-- url     : https://prove2.me/submissions/8a9cc916-45ec-46fe-8daf-dde55c3b0f39

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Theorems.hex_4c.hex_c8.Thm_GroundTheory_ProfCoh_CyclotomicLayer_finiteIndex_fixingSubgroup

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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (K : FiniteSubfield) :
    ∃ c ≠ 0, ∀ σ : Gal(ℚ̄/ℚ), σ ^ c ∈ K.1.fixingSubgroup := by
  have := finiteIndex_fixingSubgroup K
  have := K.1.fixingSubgroup.normalCore_normal
  exact ⟨K.1.fixingSubgroup.normalCore.index, Subgroup.FiniteIndex.index_ne_zero,
    fun σ => Subgroup.normalCore_le _ (Subgroup.pow_index_mem _ σ)⟩
end GroundTheory.ProfCoh.CyclotomicLayer
