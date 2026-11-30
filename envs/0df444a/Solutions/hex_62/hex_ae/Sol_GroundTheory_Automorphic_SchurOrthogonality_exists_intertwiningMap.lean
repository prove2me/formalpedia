-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.exists_intertwiningMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:06.648746+00:00
-- url     : https://prove2.me/submissions/b1c352d1-69c7-427e-88ac-3f904f06411b

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_23.hex_1d.Thm_GroundTheory_Automorphic_toDoubleContragredient_apply_apply
import Theorems.hex_71.hex_2b.Thm_GroundTheory_Automorphic_toDoubleContragredient_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπs : IsSmooth π) (hσ : IsAdmissible σ)
    (T : V →ₗ[ℂ] Module.Dual ℂ (smoothVectors (Representation.dual σ)))
    (hT : ∀ h v ψ, T (π h v) ψ = T v (contragredient σ h⁻¹ ψ)) :
    ∃ E : Representation.IntertwiningMap π σ, ∀ v ψ, T v ψ = (ψ : Module.Dual ℂ W) (E v) := by
  have hsm : ∀ v, T v ∈ smoothVectors (Representation.dual (contragredient σ)) := by
    intro v
    refine Subgroup.isOpen_mono (H₁ := stabilizerOf π v) (fun h hh => ?_) (hπs v)
    rw [mem_stabilizerOf] at hh ⊢
    ext ψ
    rw [dual_apply_apply, ← hT, hh]
  let S : V →ₗ[ℂ] smoothVectors (Representation.dual (contragredient σ)) := T.codRestrict _ hsm
  have hS : ∀ v ψ, ((S v : smoothVectors (Representation.dual (contragredient σ))) :
      Module.Dual ℂ (smoothVectors (Representation.dual σ))) ψ = T v ψ := fun _ _ => rfl
  let D := toDoubleContragredient hσ.1
  have hDb : Function.Bijective D.toLinearMap := toDoubleContragredient_bijective hσ
  let e := LinearEquiv.ofBijective D.toLinearMap hDb
  let E₀ : V →ₗ[ℂ] W := e.symm.toLinearMap ∘ₗ S
  have hE : ∀ v, D (E₀ v) = S v := fun v => e.apply_symm_apply (S v)
  have hSint : ∀ h v, S (π h v) = contragredient (contragredient σ) h (S v) := by
    intro h v
    refine Subtype.ext (LinearMap.ext fun ψ => ?_)
    rw [hS, contragredient_apply_apply, hS, hT]
  refine ⟨⟨E₀, fun h => LinearMap.ext fun v => ?_⟩, fun v ψ => ?_⟩
  · apply hDb.1
    change D (E₀ (π h v)) = D (σ h (E₀ v))
    rw [hE, D.isIntertwining, hE, hSint]
  · change T v ψ = (ψ : Module.Dual ℂ W) (E₀ v)
    rw [← toDoubleContragredient_apply_apply σ hσ.1 (E₀ v) ψ]
    change T v ψ = ((D (E₀ v) : smoothVectors (Representation.dual (contragredient σ))) :
      Module.Dual ℂ (smoothVectors (Representation.dual σ))) ψ
    rw [hE, hS]
end GroundTheory.Automorphic.SchurOrthogonality
