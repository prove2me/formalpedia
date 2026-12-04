-- Prove2me | solution 1 for GroundTheory.LocalField.isCharacter_swanCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:53:13.405558+00:00
-- url     : https://prove2.me/submissions/a334b87c-2171-49ff-b8fa-f2b4cb2881fa

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_LocalField_isCharacter_swanCharacter_of
import Theorems.hex_89.hex_70.Thm_GroundTheory_LocalField_IsCharacter_mem_spanZ_isElementary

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
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution : IsCharacter (fun σ : L ≃ₐ[K] L ↦ (swanCharacter K L σ : ℂ)) :=
  isCharacter_swanCharacter_of fun _ hχ ↦ hχ.mem_spanZ_isElementary
end GroundTheory.LocalField
