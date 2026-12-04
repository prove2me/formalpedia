-- Prove2me | solution 1 for GroundTheory.ProfCoh.IdeleLimit.toClassLimit_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:58:59.974117+00:00
-- url     : https://prove2.me/submissions/be35206c-b32a-4a93-a7e1-078d7bd5ab96

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Theorems.hex_24.hex_35.Thm_GroundTheory_ProfCoh_IdeleLimit_diag_unitsIncl
import Theorems.hex_83.hex_f5.Thm_GroundTheory_Global_IdeleClassGroup_mk_diagonal
import Theorems.hex_16.hex_5c.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.IdeleLimit.toClassLimit_of



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
namespace GroundTheory.ProfCoh.IdeleLimit
theorem _root_.solution (a : ℚ̄ˣ) : toClassLimit (diag a) = 1 := by
  obtain ⟨F, u, rfl⟩ := exists_unitsIncl a
  rw [diag_unitsIncl, diagOf, MonoidHom.comp_apply, toClassLimit_of, IdeleClassGroup.mk_diagonal,
    map_one]
end GroundTheory.ProfCoh.IdeleLimit
