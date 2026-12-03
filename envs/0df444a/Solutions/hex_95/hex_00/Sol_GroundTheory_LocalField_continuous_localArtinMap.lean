-- Prove2me | solution 1 for GroundTheory.LocalField.continuous_localArtinMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:18.749905+00:00
-- url     : https://prove2.me/submissions/9a32b750-8b77-4527-98a5-f1ea7cba9b66

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Theorems.hex_fd.hex_28.Thm_GroundTheory_LocalField_continuous_of_isOpen_ker
import Theorems.hex_45.hex_e0.Thm_GroundTheory_LocalField_ker_restrictAb_localArtinMap
import Theorems.hex_e5.hex_cc.Thm_GroundTheory_LocalField_continuous_iff_restrictAb
import Theorems.hex_44.hex_91.Thm_GroundTheory_LocalField_isOpen_range_normUnits_and_finiteIndex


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
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution : Continuous (localArtinMap K Ω) := by
  rw [continuous_iff_restrictAb]
  intro L _ _
  refine continuous_of_isOpen_ker ((restrictAb L (le_maximalAbelianExtension L)).comp
    (localArtinMap K Ω)) ?_
  rw [ker_restrictAb_localArtinMap]
  exact (isOpen_range_normUnits_and_finiteIndex (Ω := Ω) L).1
end GroundTheory.LocalField
