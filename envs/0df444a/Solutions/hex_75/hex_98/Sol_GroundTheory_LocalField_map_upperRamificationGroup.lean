-- Prove2me | solution 1 for GroundTheory.LocalField.map_upperRamificationGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:50:52.216299+00:00
-- url     : https://prove2.me/submissions/3e46fa21-cfb5-4fb6-9718-6983b08ed73c

import Mathlib
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Theorems.hex_e5.hex_6e.Thm_GroundTheory_LocalField_herbrandPsi_comp
import Theorems.hex_0b.hex_d4.Thm_GroundTheory_LocalField_map_lowerRamificationGroupReal
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L] (M : IntermediateField K L) [IsGalois K M]
namespace GroundTheory.LocalField
theorem _root_.solution (v : ℝ) :
    (upperRamificationGroup K L v).map (AlgEquiv.restrictNormalHom M) =
      upperRamificationGroup K M v := by
  rw [upperRamificationGroup, map_lowerRamificationGroupReal, ← herbrandPsi_comp M,
    herbrandPhi_herbrandPsi]
  rfl
end GroundTheory.LocalField
