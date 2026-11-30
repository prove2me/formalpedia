-- Prove2me | solution 1 for NullConeGravity.rank_ones_and_projected_density_of_cyclic_seed
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:04:52.672345+00:00
-- url     : https://prove2.me/submissions/2187637b-2f84-4e06-8b15-8cea0203172e

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Star.Subalgebra

open InnerProductSpace
open scoped Topology

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    (cyclic : DenseRange (fun a : A => (a : H →L[ℂ] H) ξ))
    (seed : rankOne ℂ ξ ξ ∈ A) :
    (∀ v w, rankOne ℂ v w ∈ closure (A : Set (H →L[ℂ] H))) ∧
    (∀ (P : H →L[ℂ] H), (∀ v, P (P v) = P v) → ∀ ψ : H, ψ ≠ 0 →
      closure (Set.range (fun a : A => P ((a : H →L[ℂ] H) ψ))) = Set.range P) := by
  have rankOnes (v w : H) : rankOne ℂ v w ∈ closure (A : Set (H →L[ℂ] H)) := by
    let orbit := fun a : A => (a : H →L[ℂ] H) ξ
    let matrixUnit := fun p : H × H => rankOne ℂ p.1 p.2
    have densePair : DenseRange (Prod.map orbit orbit) := cyclic.prodMap cyclic
    have c : Continuous matrixUnit := by
      change Continuous (fun p : H × H =>
        ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ p.2) p.1)
      exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
        ((innerSL ℂ).continuous.comp continuous_snd)).clm_apply continuous_fst
    have productMem (a b : A) : rankOne ℂ (orbit a) (orbit b) ∈ A := by
      have composed : ((a : H →L[ℂ] H) * rankOne ℂ ξ ξ) * star (b : H →L[ℂ] H) =
          rankOne ℂ (orbit a) (orbit b) := by
        change ((a : H →L[ℂ] H) ∘L rankOne ℂ ξ ξ) ∘L ContinuousLinearMap.adjoint (b : H →L[ℂ] H) = _
        rw [comp_rankOne, rankOne_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [← composed]
      have hstar : star (b : H →L[ℂ] H) ∈ A := star_mem b.property
      exact A.mul_mem (A.mul_mem a.property seed) hstar
    have subset : matrixUnit '' Set.range (Prod.map orbit orbit) ⊆ (A : Set (H →L[ℂ] H)) := by
      rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      exact productMem a b
    exact (closure_mono subset) (image_closure_subset_closure_image c
      ⟨(v, w), densePair (v, w), rfl⟩)
  refine ⟨rankOnes, ?_⟩
  intro P idem ψ nonzero
  let act := fun T : H →L[ℂ] H => P (T ψ)
  have continuousAct : Continuous act :=
    P.continuous.comp (ContinuousLinearMap.apply ℂ H ψ).continuous
  have rangeClosed : IsClosed (Set.range P) := by
    have eqFixed : Set.range P = {z | P z = z} := by
      ext z
      constructor
      · rintro ⟨v, rfl⟩
        exact idem v
      · intro hz
        exact ⟨z, hz⟩
    rw [eqFixed]
    exact isClosed_eq P.continuous continuous_id
  apply Set.Subset.antisymm
  · apply closure_minimal _ rangeClosed
    rintro _ ⟨a, rfl⟩
    exact ⟨(a : H →L[ℂ] H) ψ, rfl⟩
  · rintro _ ⟨v, rfl⟩
    let T := rankOne ℂ ((inner ℂ ψ ψ)⁻¹ • v) ψ
    have hψ : inner ℂ ψ ψ ≠ 0 := inner_self_ne_zero.mpr nonzero
    have hit : act T = P v := by
      change P (inner ℂ ψ ψ • ((inner ℂ ψ ψ)⁻¹ • v)) = P v
      rw [smul_smul, mul_inv_cancel₀ hψ, one_smul]
    have inClosure : T ∈ closure (A : Set (H →L[ℂ] H)) := rankOnes _ _
    have imageSubset : act '' (A : Set (H →L[ℂ] H)) ⊆
        Set.range (fun a : A => P ((a : H →L[ℂ] H) ψ)) := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    rw [← hit]
    exact (closure_mono imageSubset) (image_closure_subset_closure_image continuousAct
      ⟨T, inClosure, rfl⟩)
