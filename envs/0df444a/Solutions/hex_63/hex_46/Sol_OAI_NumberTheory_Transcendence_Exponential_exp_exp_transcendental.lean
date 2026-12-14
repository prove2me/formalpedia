-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.exp_exp_transcendental
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T17:37:50.97328+00:00
-- url     : https://prove2.me/submissions/931985ba-a30d-477a-bec6-d77d9cf8781e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_0a.Thm_OAI_NumberTheory_Transcendence_schanuel
import Theorems.hex_aa.hex_3f.Thm_OAI_NumberTheory_Transcendence_Exponential_algebraicIndependent_e_pi
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

open IntermediateField Set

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

theorem trdeg_le {ι : Type} [Finite ι] (x : ι → ℂ) (T : Set ℂ) (hT : ∀ t ∈ T, IsAlgebraic ℚ t) :
    Algebra.trdeg ℚ (adjoin ℚ (range x ∪ T)) ≤ Cardinal.mk ι := by
  have := halg_lemma x T hT
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (range (fun i : ι =>
      (⟨x i, subset_adjoin ℚ (range x ∪ T) (Or.inl ⟨i, rfl⟩)⟩ : adjoin ℚ (range x ∪ T))))).trans
    Cardinal.mk_range_le

theorem exp_exp_real : Transcendental ℚ (Real.exp (Real.exp 1)) := by
  intro h
  have hexp : IsAlgebraic ℚ (Complex.exp (Complex.exp 1)) := by
    have := (isAlgebraic_algHom_iff (Complex.ofRealAm.restrictScalars ℚ) Complex.ofReal_injective).2 h
    simpa [Complex.ofReal_exp] using this
  have htr : Transcendental ℚ (Real.exp 1) := by
    have h1 := OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi.comp (fun _ : Fin 1 => (0 : Fin 2)) (fun a b _ => Subsingleton.elim a b)
    simpa using (algebraicIndependent_unique_type_iff.1 h1)
  have hli : LinearIndependent ℚ ![(1 : ℂ), Complex.exp 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    simp only [Rat.smul_def] at hst
    simp at hst
    have hr : (s : ℝ) + t * Real.exp 1 = 0 := by
      have : ((s : ℝ) + t * Real.exp 1 : ℝ) = (0 : ℝ) := by
        apply Complex.ofReal_injective
        simpa [Complex.ofReal_exp] using hst
      exact this
    by_cases ht : t = 0
    · subst ht; simp at hr; exact ⟨by exact_mod_cast hr, rfl⟩
    · exfalso
      apply htr
      have : Real.exp 1 = algebraMap ℚ ℝ (-s / t) := by
        have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
        simp; field_simp; linarith
      rw [this]; exact isAlgebraic_algebraMap _
  have hlow := OAI.NumberTheory.Transcendence.schanuel 2 ![(1 : ℂ), Complex.exp 1] hli
  have hup := trdeg_le ![Complex.exp 1] ({1, Complex.exp (Complex.exp 1)} : Set ℂ) (by
    rintro t (rfl | rfl)
    · exact isAlgebraic_one
    · exact hexp)
  have hsub : (adjoin ℚ (range ![(1 : ℂ), Complex.exp 1] ∪
      range (Complex.exp ∘ ![(1 : ℂ), Complex.exp 1]))) ≤
      adjoin ℚ (range (![Complex.exp 1] : Fin 1 → ℂ) ∪ {1, Complex.exp (Complex.exp 1)}) := by
    rw [adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
    · fin_cases i
      · exact subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
      · exact subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub)
  have h21 : ((2 : ℕ) : Cardinal.{0}) ≤ ((1 : ℕ) : Cardinal.{0}) := by
    have := hlow.trans (hmono.trans hup)
    simpa using this
  have := Nat.cast_le.1 h21
  omega

end Q829

open Real in
theorem solution : Transcendental ℚ (exp (exp 1)) := Q829.exp_exp_real
