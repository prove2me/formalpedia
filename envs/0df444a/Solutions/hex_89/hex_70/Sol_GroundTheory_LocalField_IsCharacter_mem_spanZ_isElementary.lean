-- Prove2me | solution 1 for GroundTheory.LocalField.IsCharacter.mem_spanZ_isElementary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:10:32.820165+00:00
-- url     : https://prove2.me/submissions/a7474d6b-a641-4ad1-8c55-c42c562b3cf3

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_0f.hex_78.Thm_GroundTheory_LocalField_IsElementary_exists_eq_indLin
import Theorems.hex_23.hex_31.Thm_GroundTheory_LocalField_mem_spanZ_of_mono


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
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [IsGalois K L]
namespace GroundTheory.LocalField
namespace IsCharacter
theorem _root_.solution {χ : (L ≃ₐ[K] L) → ℂ} (hχ : IsCharacter χ) :
    χ ∈ spanZ (IsElementary (G := L ≃ₐ[K] L)) :=
  mem_spanZ_of_mono (fun _ hK _ hψ ↦ hK.exists_eq_indLin hψ) hχ
end IsCharacter
end GroundTheory.LocalField
