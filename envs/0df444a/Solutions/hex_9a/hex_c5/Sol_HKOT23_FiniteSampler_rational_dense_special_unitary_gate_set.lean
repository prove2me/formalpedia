-- Prove2me | solution 1 for HKOT23.FiniteSampler.rational_dense_special_unitary_gate_set
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:39.875302+00:00
-- url     : https://prove2.me/submissions/f0bb4163-873e-439a-98ac-33d353634679

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_2f.hex_41.Thm_HKOT23_FiniteSampler_two_level_special_unitary_generation
import Theorems.hex_48.hex_77.Thm_HKOT23_FiniteSampler_dense_finite_embedded_generators
import Theorems.hex_4d.hex_99.Thm_HKOT23_FiniteSampler_continuous_two_level_special_unitary_embedding
import Theorems.hex_a7.hex_a0.Thm_HKOT23_FiniteSampler_rational_two_generator_dense_SU2

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix HKOT23.FiniteSampler
open scoped ComplexConjugate

private abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

private instance (n : ℕ) : ContinuousInv (SU n) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

private instance (n : ℕ) : IsTopologicalGroup (SU n) where

private theorem scale_adj (A : Section5IntegerMatrix 2) (U : SU 2)
    (hA : A.Bounded 5) (hU : U.val = (5:ℂ)⁻¹ • A.toRational.toComplex) :
    ∃ B : Section5IntegerMatrix 2, B.Bounded 5 ∧
      (U⁻¹ : SU 2).val = (5:ℂ)⁻¹ • B.toRational.toComplex := by
  let B : Section5IntegerMatrix 2 := ⟨A.reᵀ,-A.imᵀ⟩
  refine ⟨B,⟨fun i j => hA.1 j i,fun i j => ?_⟩,?_⟩
  · simpa [B] using hA.2 j i
  · change U.valᴴ = _
    rw [hU]
    ext i j
    simp [B,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Section5IntegerMatrix.toRational,
      Section5RationalMatrix.toComplex,Complex.conj_I]

private theorem extend_num {n : ℕ} (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) (W : SU 2)
    (A : Section5IntegerMatrix 2) (hA : A.Bounded 5) (hW : W.val = (5:ℂ)⁻¹ • A.toRational.toComplex) :
    ∃ B : Section5IntegerMatrix (2+n), B.Bounded 5 ∧
      Matrix.reindex e e (Matrix.fromBlocks W.val 0 0 1) = (5:ℂ)⁻¹ • B.toRational.toComplex := by
  let re := Matrix.reindex e e (Matrix.fromBlocks A.re 0 0 (Matrix.diagonal (fun _ : Fin n => (5:ℤ))))
  let im := Matrix.reindex e e (Matrix.fromBlocks A.im 0 0 (0 : Matrix (Fin n) (Fin n) ℤ))
  let B : Section5IntegerMatrix (2+n) := ⟨re,im⟩
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases i with i|i <;> rcases j with j|j
    · simpa [B,re,Matrix.reindex_apply,Matrix.submatrix_apply] using hA.1 i j
    · simp [B,re,Matrix.reindex_apply,Matrix.submatrix_apply]
    · simp [B,re,Matrix.reindex_apply,Matrix.submatrix_apply]
    · by_cases h : i=j <;> simp [B,re,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,Matrix.one_apply,h]
  · intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases i with i|i <;> rcases j with j|j
    · simpa [B,im,Matrix.reindex_apply,Matrix.submatrix_apply] using hA.2 i j
    all_goals simp [B,im,Matrix.reindex_apply,Matrix.submatrix_apply]
  · rw [hW]
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases i with i|i <;> rcases j with j|j
    · simp [B,re,im,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
        Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex]
    · simp [B,re,im,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
        Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex]
    · simp [B,re,im,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
        Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex]
    · by_cases h : i=j <;> norm_num [B,re,im,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.smul_apply,
        smul_eq_mul,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,Matrix.one_apply,h]

open Classical in
theorem solution (n : ℕ) :
    ∃ S : Finset (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ),
      (∀ U ∈ S, U⁻¹ ∈ S) ∧
      Dense ((Subgroup.closure (S : Set (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ))) :
        Set (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ)) ∧
      ∀ U ∈ S, ∃ A : Section5IntegerMatrix (2+n), A.Bounded 5 ∧
        U.val = (5:ℂ)⁻¹ • A.toRational.toComplex := by
  obtain ⟨R,P,hR,hP,hDense⟩ := rational_two_generator_dense_SU2
  let Rnum : Section5IntegerMatrix 2 := ⟨!![3,4;-4,3],0⟩
  let Pnum : Section5IntegerMatrix 2 := ⟨!![3,0;0,3],!![4,0;0,-4]⟩
  have hrB : Rnum.Bounded 5 := by constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  have hpB : Pnum.Bounded 5 := by constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  have hrA : R.val = (5:ℂ)⁻¹ • Rnum.toRational.toComplex := by
    rw [hR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Rnum,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex,
        Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  have hpA : P.val = (5:ℂ)⁻¹ • Pnum.toRational.toComplex := by
    rw [hP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Pnum,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex,
        Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring
  obtain ⟨RiNum,hRiB,hRiA⟩ := scale_adj Rnum R hrB hrA
  obtain ⟨PiNum,hPiB,hPiA⟩ := scale_adj Pnum P hpB hpA
  let E := Fin 2 ⊕ Fin n ≃ Fin (2+n)
  have he (e : E) := continuous_two_level_special_unitary_embedding n e
  let f (e : E) := (he e).choose
  have hcont (e : E) := (he e).choose_spec.1
  have hEF (e : E) (U : SU 2) : (f e U).val = Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1) :=
    (he e).choose_spec.2 U
  have hg (H : Subgroup (SU (2+n))) (h : ∀ i x, f i x ∈ H) : H = ⊤ := by
    apply two_level_special_unitary_generation n H
    intro e W U hU
    have H' : U = f e W := Subtype.ext (hU.trans (hEF e W).symm)
    exact H' ▸ h e W
  obtain ⟨S,hs,hS,hSD⟩ := dense_finite_embedded_generators R P hDense f hcont hg
  refine ⟨S,hs,hSD,?_⟩
  intro U hU
  obtain ⟨e,hEq|hEq|hEq|hEq⟩ := hS U hU <;> subst U
  all_goals rw [hEF]
  · exact extend_num e R Rnum hrB hrA
  · exact extend_num e P Pnum hpB hpA
  · exact extend_num e R⁻¹ RiNum hRiB hRiA
  · exact extend_num e P⁻¹ PiNum hPiB hPiA
