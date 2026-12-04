-- Prove2me | solution 1 for GroundTheory.ProfCoh.IdeleLimit.mem_range_diag_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:40.050564+00:00
-- url     : https://prove2.me/submissions/b5aeb450-b395-4caf-a1bd-23fa91102fa1

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Theorems.hex_24.hex_35.Thm_GroundTheory_ProfCoh_IdeleLimit_diag_unitsIncl
import Theorems.hex_4c.hex_2a.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_diag
import Theorems.hex_e0.hex_15.Thm_GroundTheory_Global_IdeleClassGroup_ker_mk
import Theorems.hex_0b.hex_26.Thm_GroundTheory_Global_IdeleClassLimit_exists_of
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective
import Theorems.hex_3f.hex_3d.Thm_GroundTheory_ProfCoh_IdeleLimit_of_injective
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
theorem _root_.solution (z : IdeleLimit) : z ∈ diag.range ↔ toClassLimit z = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact toClassLimit_diag a
  · intro hz
    obtain ⟨F, x, rfl⟩ := exists_of z
    rw [toClassLimit_of] at hz
    have h1 : IdeleClassGroup.mk F.1 x = 1 :=
      IdeleClassLimit.of_injective F (hz.trans (map_one _).symm)
    have h2 : x ∈ (IdeleGroup.diagonal F.1).range := by
      rw [← IdeleClassGroup.ker_mk]
      exact h1
    obtain ⟨u, rfl⟩ := h2
    exact ⟨unitsIncl F u, by rw [diag_unitsIncl]; rfl⟩
end GroundTheory.ProfCoh.IdeleLimit
