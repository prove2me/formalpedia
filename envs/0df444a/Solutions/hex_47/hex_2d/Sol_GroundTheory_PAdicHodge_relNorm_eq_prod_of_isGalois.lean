-- Prove2me | solution 1 for GroundTheory.PAdicHodge.relNorm_eq_prod_of_isGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:24.581955+00:00
-- url     : https://prove2.me/submissions/c3350658-fcff-42f4-89eb-1212cc067e0a

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Theorems.hex_1c.hex_e6.Thm_GroundTheory_PAdicHodge_isScalarTower_base_inclAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {E E' : IntermediateField K Ω} (h : E ≤ E') [FiniteDimensional K E']
    [IsGalois K E'] (H : Subgroup Gal(E'/K)) [Fintype H]
    (hH : ∀ g, g ∈ H ↔ ∀ z : E', (z : Ω) ∈ E → (g z : Ω) = z) {y : Ω} (hy : y ∈ E') :
    relNorm h y = ∏ g : H, ((g : Gal(E'/K)) ⟨y, hy⟩ : Ω) := by
  letI := inclAlgebra h
  haveI := isScalarTower_base_inclAlgebra h
  haveI : IsGalois E E' := IsGalois.tower_top_of_isGalois K E E'
  haveI : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite K E E'
  have hcoe : ∀ e : E, ((algebraMap E E' e : E') : Ω) = e := fun e ↦ rfl
  rw [relNorm_of_mem _ hy, ← hcoe, Algebra.norm_eq_prod_automorphisms, IntermediateField.coe_prod]
  have hmem : ∀ τ : Gal(E'/E), τ.restrictScalars K ∈ H := fun τ ↦ (hH _).mpr fun z hz ↦ by
    obtain ⟨e, rfl⟩ : ∃ e : E, algebraMap E E' e = z := ⟨⟨z, hz⟩, Subtype.ext rfl⟩
    rw [AlgEquiv.restrictScalars_apply, τ.commutes]
  let φ : Gal(E'/E) → H := fun τ ↦ ⟨τ.restrictScalars K, hmem τ⟩
  refine Fintype.prod_bijective φ ⟨fun τ₁ τ₂ h ↦ ?_, fun g ↦ ?_⟩ _ _ fun τ ↦ rfl
  · refine AlgEquiv.ext fun z ↦ ?_
    have := congrArg (fun g : H ↦ ((g : Gal(E'/K)) z)) h
    exact this
  · have hg : ∀ e : E, (g : Gal(E'/K)) (algebraMap E E' e) = algebraMap E E' e := fun e ↦
      Subtype.ext ((hH g).mp g.2 (algebraMap E E' e) (by rw [hcoe]; exact e.2))
    refine ⟨AlgEquiv.ofRingEquiv (f := (g : Gal(E'/K)).toRingEquiv) hg, Subtype.ext ?_⟩
    exact AlgEquiv.ext fun z ↦ rfl
end GroundTheory.PAdicHodge
