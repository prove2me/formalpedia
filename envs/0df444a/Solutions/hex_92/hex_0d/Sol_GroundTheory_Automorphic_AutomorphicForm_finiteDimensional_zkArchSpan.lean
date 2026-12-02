-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.finiteDimensional_zkArchSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:20.581666+00:00
-- url     : https://prove2.me/submissions/cc7484bd-64ea-4ce0-b337-5756e4857d59

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_e9.hex_e7.Thm_GroundTheory_Automorphic_AutomorphicForm_finiteDimensional_archKSpan
import Theorems.hex_89.hex_b8.Thm_GroundTheory_Automorphic_AutomorphicForm_isZFinite_of_mem_archKSpan
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (hK : IsKFinite (φ : AdelicGLn.AdelicGL K n → ℂ))
    (hZ : IsZFinite φ) : FiniteDimensional ℂ (zkArchSpan φ) := by
  have : FiniteDimensional ℂ (archKSpan φ) := finiteDimensional_archKSpan φ hK
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional (archKSpan φ)).2 this
  set S : s → Submodule ℂ (archSmooth K n) := fun x =>
    Submodule.span ℂ ((fun z => uAction z (x : archSmooth K n)) ''
      ((isExpLieAlgebra K n).centerU : Set (UEnv K n)))
  have : ∀ x, FiniteDimensional ℂ (S x) := fun x =>
    isZFinite_of_mem_archKSpan φ hZ (hs ▸ Submodule.subset_span x.2)
  suffices hle : zkArchSpan φ ≤ ⨆ x, S x from Submodule.finiteDimensional_of_le hle
  refine Submodule.span_le.2 ?_
  rintro _ ⟨z, hz, ψ, hψ, rfl⟩
  rw [← hs] at hψ
  change uAction z ψ ∈ ⨆ x, S x
  refine Submodule.span_induction (p := fun ψ _ => uAction z ψ ∈ ⨆ x, S x) ?_ ?_ ?_ ?_ hψ
  · intro x hx
    exact Submodule.mem_iSup_of_mem ⟨x, hx⟩ (Submodule.subset_span ⟨z, hz, rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
end GroundTheory.Automorphic.AutomorphicForm
