-- Prove2me | solution 1 for GroundTheory.ProfCoh.IdeleLimit.diag_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:37.877966+00:00
-- url     : https://prove2.me/submissions/e3d2f3d6-f2d5-4785-a35b-9be8f0ca77ba

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Theorems.hex_24.hex_35.Thm_GroundTheory_ProfCoh_IdeleLimit_diag_unitsIncl
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
import Theorems.hex_8b.hex_52.Thm_GroundTheory_Global_IdeleGroup_diagonal_injective
import Theorems.hex_3f.hex_3d.Thm_GroundTheory_ProfCoh_IdeleLimit_of_injective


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
theorem _root_.solution : Function.Injective diag := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨F, u, rfl⟩ := exists_unitsIncl a
  rw [diag_unitsIncl] at ha
  have h1 : IdeleGroup.diagonal F.1 u = 1 := of_injective F (ha.trans (map_one _).symm)
  rw [IdeleGroup.diagonal_injective F.1 (h1.trans (map_one _).symm), map_one]
end GroundTheory.ProfCoh.IdeleLimit
