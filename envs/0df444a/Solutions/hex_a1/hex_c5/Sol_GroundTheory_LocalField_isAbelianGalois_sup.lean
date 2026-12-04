-- Prove2me | solution 1 for GroundTheory.LocalField.isAbelianGalois_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:26.182194+00:00
-- url     : https://prove2.me/submissions/5d17e2d0-9a5b-475d-8c31-f35cb4d08f9a

import Mathlib
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Theorems.hex_74.hex_f0.Thm_GroundTheory_LocalField_isAbelianGalois_of_le_maximalAbelianExtension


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
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.LocalField
theorem _root_.solution (L L' : IntermediateField K Ω) [IsAbelianGalois K L]
    [IsAbelianGalois K L'] : IsAbelianGalois K (L ⊔ L' : IntermediateField K Ω) :=
  isAbelianGalois_of_le_maximalAbelianExtension _
    (sup_le (le_maximalAbelianExtension L) (le_maximalAbelianExtension L'))
end GroundTheory.LocalField
