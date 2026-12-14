-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T17:37:50.400693+00:00
-- url     : https://prove2.me/submissions/b3cf337d-8290-4abe-88d3-215f6c77e718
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


open MvPolynomial in
theorem smul_unit {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] {x : ι → A}
    (hx : AlgebraicIndependent K x) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent K (fun i => c i • x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval (fun i => C (c i) * X i)
  let ψ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval (fun i => C (c i)⁻¹ * X i)
  have h1 : (aeval (fun i => c i • x i) : MvPolynomial ι K →ₐ[K] A) = (aeval x).comp φ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [φ, Algebra.smul_def]
  have h2 : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [φ, ψ]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]
  have hφ : Function.Injective φ := Function.LeftInverse.injective (g := ψ) (fun p => by
    simpa using congrArg (fun f => f p) h2)
  rw [h1]
  exact hx.comp hφ

theorem lin_indep_one_I_pi : LinearIndependent ℚ ![(1 : ℂ), Complex.I * Real.pi] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  simp only [Rat.smul_def] at h
  simp at h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  exact ⟨hre, him⟩

theorem alg_indep_e_Ipi : AlgebraicIndependent ℚ ![Complex.exp 1, Complex.I * Real.pi] := by
  refine alg_indep_of_trdeg _ ({1, -1} : Set ℂ) ?_ (adjoin ℚ (range ![(1:ℂ), Complex.I * Real.pi] ∪
    range (fun i => Complex.exp (![(1:ℂ), Complex.I * Real.pi] i)))) ?_ ?_
  · rintro t (rfl | rfl)
    · exact isAlgebraic_one
    · exact isAlgebraic_one.neg
  · rw [adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact subset_adjoin ℚ _ (Or.inl ⟨1, rfl⟩)
    · fin_cases i
      · exact subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
      · have : Complex.exp (Complex.I * Real.pi) = -1 := by
          rw [mul_comm]; exact Complex.exp_pi_mul_I
        show Complex.exp (Complex.I * Real.pi) ∈ _
        rw [this]
        exact subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  · have := OAI.NumberTheory.Transcendence.schanuel 2 ![(1:ℂ), Complex.I * Real.pi] lin_indep_one_I_pi
    rw [Cardinal.mk_fin]
    exact this

theorem alg_indep_e_pi_complex :
    AlgebraicIndependent ℚ ![Complex.exp 1, (Real.pi : ℂ)] := by
  have h1 := alg_indep_e_Ipi
  have hA : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  have h2 : AlgebraicIndependent (algebraicClosure ℚ ℂ) ![Complex.exp 1, Complex.I * Real.pi] :=
    h1.extendScalars (algebraicClosure ℚ ℂ)
  have hI : (Complex.I : ℂ) ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 Complex.isIntegral_rat_I.isAlgebraic
  let c : Fin 2 → algebraicClosure ℚ ℂ := ![1, -⟨Complex.I, hI⟩]
  have hc : ∀ i, c i ≠ 0 := by
    intro i; fin_cases i
    · simp [c]
    · simp [c]; intro h; exact Complex.I_ne_zero (congrArg Subtype.val h)
  have h3 := smul_unit h2 c hc
  have h4 : (fun i => c i • (![Complex.exp 1, Complex.I * Real.pi] : Fin 2 → ℂ) i) =
      ![Complex.exp 1, (Real.pi : ℂ)] := by
    funext i; fin_cases i
    · simp [c]
    · simp [c, Algebra.smul_def]
      rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [h4] at h3
  exact h3.restrictScalars (R := ℚ) (K := algebraicClosure ℚ ℂ) (by
    exact (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective)

theorem e_pi_real : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := by
  have h := alg_indep_e_pi_complex
  refine AlgebraicIndependent.of_comp (Complex.ofRealAm.restrictScalars ℚ) ?_
  convert h using 1
  funext i; fin_cases i
  · simp [Complex.ofReal_exp]
  · simp

end Q829

open Real in
theorem solution : AlgebraicIndependent ℚ ![exp 1, π] := Q829.e_pi_real
