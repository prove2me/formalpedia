-- Prove2me | solution 1 for GroundTheory.ProfCoh.IdeleLimit.diag_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:38.73448+00:00
-- url     : https://prove2.me/submissions/b0aabbc5-01b9-4a09-94af-b0423821bd04

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Theorems.hex_24.hex_35.Thm_GroundTheory_ProfCoh_IdeleLimit_diag_unitsIncl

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
open NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
namespace GroundTheory.ProfCoh.IdeleLimit
theorem _root_.solution (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (a : ℚ̄ˣ) :
    diag (Units.map (σ : ℚ̄ →* ℚ̄) a) = σ • diag a := by
  obtain ⟨F, u, rfl⟩ := exists_unitsIncl a
  have h : Units.map (σ : ℚ̄ →* ℚ̄) (unitsIncl F u) =
      unitsIncl (map σ F) (Units.map (mapEquiv σ F : F.1 →* (map σ F).1) u) := Units.ext rfl
  rw [h, diag_unitsIncl, diag_unitsIncl, diagOf, diagOf, MonoidHom.comp_apply, MonoidHom.comp_apply,
    smul_of, ideleEquiv_diagonal]
end GroundTheory.ProfCoh.IdeleLimit
