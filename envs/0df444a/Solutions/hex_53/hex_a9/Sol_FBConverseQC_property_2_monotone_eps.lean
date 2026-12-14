-- Prove2me | solution 1 for FBConverseQC.property_2_monotone_eps
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:25.284289+00:00
-- url     : https://prove2.me/submissions/c85b013d-779d-40cd-a695-da0d76bf0b98

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix FBConverseQC
open scoped ComplexOrder Kronecker MatrixOrder

private lemma trace_idTensor {a b r : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    {E : QMap a b} (hE : IsTP E) (X : Matrix (r × a) (r × a) ℂ) :
    (idTensor r E X).trace = X.trace := by
  have unitTrace {s : Type} [Fintype s] [DecidableEq s] (i j : s) :
      (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  unfold IsTP at hE
  simp only [idTensor, tensorMap, ofKernel, LinearMap.sum_apply, LinearMap.smulRight_apply,
    entryLinearMap_apply, LinearMap.id_apply, trace_sum, trace_smul, trace_kronecker, hE,
    unitTrace, smul_eq_mul]
  simp [Matrix.trace, Fintype.sum_prod_type, mul_ite]

private lemma trace_purif {a : Type} [Fintype a] [DecidableEq a]
    {ρ : Matrix a a ℂ} (hρ : IsState ρ) : (purif ρ).trace = 1 := by
  have hsqrt : CFC.sqrt ρ = msqrt ρ := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ ρ hρ.1.nonneg]
    unfold msqrt Real.sqrt
    rfl
  have hsq : msqrt ρ * msqrt ρ = ρ := by
    rw [← hsqrt, CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg]
  rw [purif, trace_mul_cycle, ← mul_kronecker_mul, one_mul, hsq]
  refine Eq.trans ?_ hρ.2
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, maxEnt, Matrix.one_apply,
    ite_and, mul_ite, ite_mul]

private lemma trace_test_nonneg {s : Type} [Fintype s] [DecidableEq s]
    {A T : Matrix s s ℂ} (hA : A.PosSemidef) (hT : IsTest T) :
    0 ≤ (A * T).trace.re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.1.nonneg
  rw [hB, star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

private lemma compare_tests {s : Type} [Fintype s] [DecidableEq s]
    {τ₀ τ₁ : Matrix s s ℂ} (h₀ : τ₀.trace = 1) (h₁ : IsState τ₁)
    {ϵ ϵ' : ℝ} (hϵ : 0 ≤ ϵ) (hle : ϵ ≤ ϵ') :
    0 ≤ betaALL ϵ' τ₀ τ₁ ∧ betaALL ϵ' τ₀ τ₁ ≤ betaALL ϵ τ₀ τ₁ ∧ betaALL ϵ τ₀ τ₁ ≤ 1 := by
  let tests (δ : ℝ) := {T : Matrix s s ℂ // IsTest T ∧ 1 - (τ₀ * T).trace.re ≤ δ}
  let I : tests ϵ := ⟨1, ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩,
    by simpa [h₀] using hϵ⟩
  have bound (δ : ℝ) : BddBelow (Set.range fun T : tests δ => (τ₁ * T.1).trace.re) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact trace_test_nonneg h₁.1 T.2.1
  unfold betaALL
  refine ⟨Real.iInf_nonneg fun T => trace_test_nonneg h₁.1 T.2.1, ?_, ?_⟩
  · let : Nonempty (tests ϵ) := ⟨I⟩
    apply ciInf_mono_of_forall_exists (bound ϵ')
    intro T
    exact ⟨⟨T.1, T.2.1, T.2.2.trans hle⟩, le_rfl⟩
  · apply ciInf_le_of_le (bound ϵ) I
    simp [I, h₁.2]

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (E : QMap a b) (hE : IsCPTP E) (ρ : Matrix a a ℂ) (hρ : IsState ρ) (ϵ ϵ' : ℝ) (hϵ0 : 0 ≤ ϵ)
    (hle : ϵ ≤ ϵ') (hϵ1 : ϵ' ≤ 1) :
    betaChanALL ϵ' E ρ ≤ betaChanALL ϵ E ρ ∧
      (⨅ ρ' : {ρ' : Matrix a a ℂ // IsState ρ'}, betaChanALL ϵ' E ρ'.1) ≤
        ⨅ ρ' : {ρ' : Matrix a a ℂ // IsState ρ'}, betaChanALL ϵ E ρ'.1 := by
  -- The comparison in fact needs no upper bound on the relaxed tolerance.
  have pointwise (R : Matrix a a ℂ) (hR : IsState R) :
      0 ≤ betaChanALL ϵ' E R ∧ betaChanALL ϵ' E R ≤ betaChanALL ϵ E R := by
    have h₀ : (idTensor a E (purif R)).trace = 1 :=
      (trace_idTensor hE.2 _).trans (trace_purif hR)
    have alt (σ : {σ : Matrix b b ℂ // IsState σ}) : IsState (Rᵀ ⊗ₖ σ.1) :=
      ⟨hR.1.transpose.kronecker σ.2.1, by rw [trace_kronecker, trace_transpose, hR.2, σ.2.2, one_mul]⟩
    have cmp := fun σ => compare_tests h₀ (alt σ) hϵ0 hle
    unfold betaChanALL
    refine ⟨Real.iSup_nonneg fun σ => (cmp σ).1, ciSup_mono ?_ fun σ => (cmp σ).2.1⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact (cmp σ).2.2
  refine ⟨(pointwise ρ hρ).2, ciInf_mono ?_ fun R => (pointwise R.1 R.2).2⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨R, rfl⟩
  exact (pointwise R.1 R.2).1
