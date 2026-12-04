-- Prove2me | solution 1 for GroundTheory.LocalField.exists_nat_artinConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:09:42.878623+00:00
-- url     : https://prove2.me/submissions/b4fac4f8-028e-43c4-ac2f-0a325d4c1ebf

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_a1.hex_56.Thm_GroundTheory_LocalField_exists_nat_artinConductor_of_mem_spanZ
import Theorems.hex_89.hex_70.Thm_GroundTheory_LocalField_IsCharacter_mem_spanZ_isElementary
import Theorems.hex_5d.hex_11.Thm_GroundTheory_LocalField_isCharacter_character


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
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) : ∃ n : ℕ, artinConductor ρ = n :=
  exists_nat_artinConductor_of_mem_spanZ ρ (isCharacter_character ρ).mem_spanZ_isElementary
end GroundTheory.LocalField
