-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLattice_eq_zero_of_forall_algHom_complex_01a5a1238cf2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:33:28.321232+00:00
-- url     : https://prove2.me/submissions/8aedd49e-2ee2-48ae-a4e2-9a4fdd9c7ebe

import Mathlib
import Definitions.hex_95.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_StatementsInj
import Definitions.hex_12.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_Imports
import Definitions.hex_de.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_PAffineNull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField TensorProduct ComplexAt
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLattice
namespace GroundTheory.Heights₂.Heights.SectionsLattice
theorem _root_.solution {C : Type} [CommRing C] [Algebra ℂ C]
    [Algebra.FiniteType ℂ C] [IsReduced C] (g : C) (hg : ∀ ψ : C →ₐ[ℂ] ℂ, ψ g = 0) : g = 0 := by
  have : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := ℂ)
  have hj : (⊥ : Ideal C).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced]
  suffices g ∈ (⊥ : Ideal C).jacobson by rwa [hj, Ideal.mem_bot] at this
  refine Ideal.mem_sInf.mpr fun m ⟨_, hm⟩ ↦ ?_
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType ℂ (C ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ m) (Ideal.Quotient.mkₐ_surjective ℂ m)
  have : Module.Finite ℂ (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (C ⧸ m)
  let e : C ⧸ m →ₐ[ℂ] ℂ := IsAlgClosed.lift
  have h0 : e (Ideal.Quotient.mk m g) = 0 := hg (e.comp (Ideal.Quotient.mkₐ ℂ m))
  rw [map_eq_zero_iff e e.toRingHom.injective, Ideal.Quotient.eq_zero_iff_mem] at h0
  exact h0
end GroundTheory.Heights₂.Heights.SectionsLattice
