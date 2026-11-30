-- Prove2me | solution 1 for GroundTheory.LocalField.IsUnramifiedSubextension.isCyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T02:07:03.515247+00:00
-- url     : https://prove2.me/submissions/45073f02-bc17-4d21-a52e-26000e25a387

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_20.hex_b6.Thm_GroundTheory_LocalField_finiteExtensionStructure_isNonarchimedeanLocalField
import Theorems.hex_bb.hex_58.Thm_GroundTheory_LocalField_finiteExtensionStructure_valuativeExtension
import Theorems.hex_e7.hex_cc.Thm_GroundTheory_LocalField_isCyclic_of_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ksep : Type*} [Field Ksep] [Algebra K Ksep]
namespace GroundTheory.LocalField
namespace IsUnramifiedSubextension
theorem _root_.solution {E : IntermediateField K Ksep}
    (hE : IsUnramifiedSubextension E) : IsCyclic (E ≃ₐ[K] E) := by
  have := hE.1
  let := (finiteExtensionStructure K E).rel
  let := (finiteExtensionStructure K E).top
  have := finiteExtensionStructure_isNonarchimedeanLocalField K E
  have := finiteExtensionStructure_valuativeExtension K E
  exact isCyclic_of_unramified K E hE.ramificationIndex_eq_one
end IsUnramifiedSubextension
end GroundTheory.LocalField
