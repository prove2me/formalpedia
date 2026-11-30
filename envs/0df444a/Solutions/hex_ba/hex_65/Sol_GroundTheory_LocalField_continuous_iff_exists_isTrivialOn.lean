-- Prove2me | solution 1 for GroundTheory.LocalField.continuous_iff_exists_isTrivialOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:58:01.337675+00:00
-- url     : https://prove2.me/submissions/c8e6902b-0c48-4cf5-9a39-7ee6638472a5

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Theorems.hex_f7.hex_97.Thm_GroundTheory_LocalField_continuous_of_isTrivialOn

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
open ValuativeRel Topology Filter
open scoped WithZero Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.LocalField
theorem _root_.solution (χ : AddChar K Circle) :
    Continuous χ ↔ ∃ n, IsTrivialOn χ n :=
  ⟨exists_isTrivialOn χ, fun ⟨_, h⟩ => continuous_of_isTrivialOn h⟩
end GroundTheory.LocalField
