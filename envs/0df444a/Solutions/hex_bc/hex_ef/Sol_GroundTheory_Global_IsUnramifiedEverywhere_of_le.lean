-- Prove2me | solution 1 for GroundTheory.Global.IsUnramifiedEverywhere.of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:41.112774+00:00
-- url     : https://prove2.me/submissions/4f659e9c-7958-4a1a-83f1-ef73d5df77eb

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Theorems.hex_bb.hex_8d.Thm_GroundTheory_LocalField_finiteDimensional_of_le
import Theorems.hex_3d.hex_4a.Thm_GroundTheory_LocalField_isUnramified_iff
import Theorems.hex_e6.hex_9a.Thm_GroundTheory_ProfCoh_finiteDimensional_of_le
import Theorems.hex_72.hex_3e.Thm_GroundTheory_ProfCoh_isUnramifiedIn_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
namespace GroundTheory.Global
namespace IsUnramifiedEverywhere
theorem _root_.solution {E M : IntermediateField K Ω} (hEM : E ≤ M) [FiniteDimensional K M]
    (hM : IsUnramifiedEverywhere K M) : IsUnramifiedEverywhere K E := by
  refine ⟨fun v ↦ GroundTheory.ProfCoh.isUnramifiedIn_of_le hEM v (hM.1 v), fun v w hw ↦ ?_⟩
  have : FiniteDimensional K E := GroundTheory.ProfCoh.finiteDimensional_of_le hEM
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite E M := Module.Finite.of_restrictScalars_finite K E M
  obtain ⟨w', rfl⟩ := NumberField.InfinitePlace.comap_surjective (K := M) w
  rw [NumberField.InfinitePlace.isUnramified_iff]
  by_cases hv : v.IsReal
  · left
    have hc : w'.comap (algebraMap K M) = v := by
      rw [IsScalarTower.algebraMap_eq K E M, NumberField.InfinitePlace.comap_comp, hw]
    have hw'r : w'.IsReal := (NumberField.InfinitePlace.isUnramified_iff.1 (hM.2 v w' hc)).resolve_right
      (by rw [hc]; exact NumberField.InfinitePlace.not_isComplex_iff_isReal.2 hv)
    exact hw'r.comap _
  · right
    rw [hw]
    exact NumberField.InfinitePlace.not_isReal_iff_isComplex.1 hv
end IsUnramifiedEverywhere
end GroundTheory.Global
