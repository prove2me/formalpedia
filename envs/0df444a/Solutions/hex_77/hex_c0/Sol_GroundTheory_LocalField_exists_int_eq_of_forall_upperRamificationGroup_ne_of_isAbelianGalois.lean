-- Prove2me | solution 1 for GroundTheory.LocalField.exists_int_eq_of_forall_upperRamificationGroup_ne_of_isAbelianGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:38:59.037715+00:00
-- url     : https://prove2.me/submissions/73737fe3-0ba4-426a-ac68-13a37fcb7219

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Theorems.hex_0e.hex_fc.Thm_GroundTheory_LocalField_exists_int_eq_of_forall_upperRamificationGroup_ne
import Theorems.hex_f7.hex_45.Thm_GroundTheory_LocalField_map_upperRamificationGroup_autCongr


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
namespace GroundTheory.LocalField
theorem _root_.solution
    {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsAbelianGalois K M] {v : ℝ}
    (h : ∀ w, v < w → upperRamificationGroup K M w ≠ upperRamificationGroup K M v) :
    ∃ m : ℤ, v = m := by
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let E : IntermediateField K (SeparableClosure K) := ι.fieldRange
  let e : M ≃ₐ[K] E := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  have : IsAbelianGalois K E := IsAbelianGalois.of_algHom (M := M) e.symm.toAlgHom
  apply exists_int_eq_of_forall_upperRamificationGroup_ne E
  intro w hw heq
  apply h w hw
  rw [← map_upperRamificationGroup_autCongr e w, ← map_upperRamificationGroup_autCongr e v] at heq
  exact Subgroup.map_injective e.autCongr.injective heq
end GroundTheory.LocalField
