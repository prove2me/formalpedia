-- Prove2me | solution 1 for GroundTheory.LocalField.artinConductor_charRep_eq_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:47:06.622553+00:00
-- url     : https://prove2.me/submissions/72c88916-807c-4654-b5ae-b92547b39646

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Theorems.hex_0c.hex_9e.Thm_GroundTheory_LocalField_artinConductor_charRep_comp_restrictAut_eq_conductor
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply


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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] (ψ : (L ≃ₐ[K] L) →* ℂˣ) (hψ : Function.Injective ψ) :
    artinConductor (charRep ψ) = conductor L := by
  have h := artinConductor_charRep_comp_restrictAut_eq_conductor (le_refl L) ψ hψ
  have hid : restrictAut (le_refl L) = MonoidHom.id (L ≃ₐ[K] L) := by
    ext σ x
    rw [restrictAut_apply]
    rfl
  rwa [hid, MonoidHom.comp_id] at h
end GroundTheory.LocalField
