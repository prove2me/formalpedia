-- Prove2me | solution 1 for GroundTheory.PAdicHodge.upperIndex_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:03.337063+00:00
-- url     : https://prove2.me/submissions/270abc2b-f97b-4220-b9a4-537d616fd00b

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Theorems.hex_90.hex_4c.Thm_GroundTheory_LocalField_relIndex_pos_of_finite
import Theorems.hex_7c.hex_19.Thm_GroundTheory_LocalField_upperRamificationGroup_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Monotone (upperIndex K L) := fun _ b h ↦
  Subgroup.relIndex_le_of_le_left (upperRamificationGroup_antitone K L h) (by
    have := relIndex_pos_of_finite (upperRamificationGroup K L b) (lowerRamificationGroup K L 0)
    exact_mod_cast this.ne')
end GroundTheory.PAdicHodge
