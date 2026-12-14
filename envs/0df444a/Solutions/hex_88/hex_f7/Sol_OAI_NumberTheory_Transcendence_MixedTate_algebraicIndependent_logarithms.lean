-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T17:37:50.335825+00:00
-- url     : https://prove2.me/submissions/1bb29fa5-4bc0-461d-a19b-60b1799e25f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_0a.Thm_OAI_NumberTheory_Transcendence_schanuel
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open IntermediateField Set
universe u

namespace Q829

attribute [-instance] instCommCStarAlgebraComplex

theorem halg_lemma {ι : Type} (x : ι → ℂ) (T : Set ℂ) (hT : ∀ t ∈ T, IsAlgebraic ℚ t) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (range (fun i : ι =>
      (⟨x i, subset_adjoin ℚ (range x ∪ T) (Or.inl ⟨i, rfl⟩)⟩ : adjoin ℚ (range x ∪ T)))))
      (adjoin ℚ (range x ∪ T)) := by
  set F := adjoin ℚ (range x ∪ T) with hF
  let x' : ι → F := fun i => ⟨x i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (range x')) F := by
    constructor
    intro y
    obtain ⟨y, hy⟩ := y
    have key : ∀ a : ℂ, (ha : a ∈ F) → IsAlgebraic (IntermediateField.adjoin ℚ (range x')) (⟨a, ha⟩ : F) := by
      intro a ha
      induction ha using IntermediateField.adjoin_induction with
      | mem a ha =>
        rcases ha with ⟨i, rfl⟩ | ha
        · have : (⟨x i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩ : F) = algebraMap (IntermediateField.adjoin ℚ (range x')) F
              ⟨x' i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ := rfl
          rw [this]; exact isAlgebraic_algebraMap _
        · have h1 : IsAlgebraic ℚ (⟨a, subset_adjoin ℚ _ (Or.inr ha)⟩ : F) :=
            (isAlgebraic_algHom_iff (F.val : F →ₐ[ℚ] ℂ) F.val.injective).1 (hT a ha)
          exact h1.tower_top _
      | algebraMap r =>
        have h1 : IsAlgebraic ℚ (algebraMap ℚ F r) := isAlgebraic_algebraMap r
        exact h1.tower_top _
      | add a b ha hb iha ihb => exact IsAlgebraic.add iha ihb
      | inv a ha iha => exact IsAlgebraic.inv iha
      | mul a b ha hb iha ihb => exact IsAlgebraic.mul iha ihb
    exact key y hy
  exact (isAlgebraic_adjoin_iff_top).1 halg

theorem alg_indep_of_trdeg {ι : Type} [Finite ι] (x : ι → ℂ) (T : Set ℂ)
    (hT : ∀ t ∈ T, IsAlgebraic ℚ t) (F' : IntermediateField ℚ ℂ)
    (hF' : F' ≤ adjoin ℚ (range x ∪ T)) (h : Cardinal.mk ι ≤ Algebra.trdeg ℚ F') :
    AlgebraicIndependent ℚ x := by
  set F := adjoin ℚ (range x ∪ T) with hF
  let x' : ι → F := fun i => ⟨x i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
  have hle : Algebra.trdeg ℚ F' ≤ Algebra.trdeg ℚ F :=
    trdeg_le_of_injective (IntermediateField.inclusion hF') (IntermediateField.inclusion_injective hF')
  have := halg_lemma x T hT
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ x' (h.trans hle)
  exact hb.1.map' (f := (F.val : F →ₐ[ℚ] ℂ)) F.val.injective

theorem alg_indep_of_fin {n : ℕ} (z : Fin n → ℂ) (hz : LinearIndependent ℚ z)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) : AlgebraicIndependent ℚ z := by
  refine alg_indep_of_trdeg z (range (fun i => Complex.exp (z i))) (by
    rintro _ ⟨i, rfl⟩; exact he i) _ le_rfl ?_
  have := OAI.NumberTheory.Transcendence.schanuel n z hz
  rw [Cardinal.mk_fin]
  exact this


theorem logs_general {ι : Type u} (ℓ : ι → ℂ)
    (h : ∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ)
    (hl : LinearIndependent ℚ ℓ) : AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ := by
  have hQ : AlgebraicIndependent ℚ ℓ := by
    refine algebraicIndependent_of_finite_type fun t ht => ?_
    have : Finite t := ht.to_subtype
    have hfin := Finite.exists_equiv_fin t
    obtain ⟨n, ⟨e⟩⟩ := hfin
    have hl' : LinearIndependent ℚ (fun i : t => ℓ i) := hl.comp _ Subtype.val_injective
    have h1 : LinearIndependent ℚ ((fun i : t => ℓ i) ∘ e.symm) := hl'.comp _ e.symm.injective
    have h2 : ∀ j, IsAlgebraic ℚ (Complex.exp (((fun i : t => ℓ i) ∘ e.symm) j)) := fun j =>
      (mem_algebraicClosure_iff).1 (h _)
    have h3 := alg_indep_of_fin _ h1 h2
    exact (algebraicIndependent_equiv e.symm).1 h3
  have hA : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  exact hQ.extendScalars (algebraicClosure ℚ ℂ)

end Q829

attribute [-instance] instCommCStarAlgebraComplex

theorem solution :
    ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ :=
  fun ι ℓ h hl => Q829.logs_general ℓ h hl
