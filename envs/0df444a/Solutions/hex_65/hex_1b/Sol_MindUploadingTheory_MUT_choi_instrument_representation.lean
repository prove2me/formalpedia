-- Prove2me | solution 1 for MindUploadingTheory.MUT_choi_instrument_representation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:01:42.314019+00:00
-- url     : https://prove2.me/submissions/400ae878-26e4-49f1-93a3-9d8f8120fd70

import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fintype.BigOperators

open MindUploadingTheory
open scoped BigOperators Matrix ComplexOrder MatrixOrder
set_option maxHeartbeats 500000

private def p2mGram {I R κ : Type} [Fintype κ]
    (K : κ → Matrix (R × I) I ℂ) (r : R) :
    Matrix (I × I) (I × I) ℂ :=
  let V : Matrix (I × I) κ ℂ := fun ia k => K k (r,ia.2) ia.1
  V * Vᴴ

private theorem p2mGram_entry {I R κ : Type} [Fintype κ]
    (K : κ → Matrix (R × I) I ℂ) (r : R) (i a j b : I) :
    p2mGram K r (i,a) (j,b) = ∑ k, K k (r,a) i * star (K k (r,b) j) := by
  rfl

private theorem p2mGram_trace {I R κ : Type} [Fintype R] [Fintype I] [Fintype κ]
    (K : κ → Matrix (R × I) I ℂ) (i j : I) :
    (∑ r, WildeQIT.partialTraceRight (p2mGram K r)) j i =
      (∑ k, (K k)ᴴ * K k) i j := by
  classical
  simp only [Matrix.sum_apply, WildeQIT.partialTraceRight, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  change (∑ r : R, ∑ a : I, p2mGram K r (j,a) (i,a)) = _
  simp_rw [p2mGram_entry]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : I, ∑ k : κ, ∑ r : R, K k (r,a) j * star (K k (r,a) i) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [mul_comm]

private theorem p2mGram_action {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N : WildeQIT.QChannel I (R × I)) (r : R) (X : Matrix I I ℂ) :
    MUT_recordBranch N r X = MUT_choiAction (p2mGram N.K r) X := by
  classical
  ext a b
  change (∑ k, N.K k * X * (N.K k)ᴴ) (r,a) (r,b) =
    ∑ i, ∑ j, X i j * p2mGram N.K r (i,a) (j,b)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    p2mGram_entry, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : I, ∑ i : I, ∑ k : N.ι,
        (N.K k (r,a) i * X i j) * star (N.K k (r,b) j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      ext i
      congr 1
      ext j
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl

private theorem p2mChoi_unit {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix (I × I) (I × I) ℂ) (i j a b : I) :
    MUT_choiAction A (Matrix.single i j 1) a b = A (i,a) (j,b) := by
  change (∑ x, ∑ y, Matrix.single i j (1 : ℂ) x y * A (x,a) (y,b)) = _
  simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hn
    simp [Ne.symm hn]
  · simp

theorem solution {I R : Type}
    [Fintype I] [Fintype R] [DecidableEq I] [Nonempty I] [Nonempty R]
    (J : R → Matrix (I × I) (I × I) ℂ) :
    MUT_choiInstrument J ↔
      ∃ N : WildeQIT.QChannel I (R × I), ∀ r X,
        MUT_recordBranch N r X = MUT_choiAction (J r) X := by
  classical
  constructor
  · rintro ⟨hPSD, hTrace⟩
    have hfactor (r : R) : ∃ V : Matrix (I × I) (I × I) ℂ, V * Vᴴ = J r := by
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPSD r).nonneg
      exact ⟨Bᴴ, by simpa only [Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using hB.symm⟩
    choose V hV using hfactor
    let κ := R × (I × I)
    let K (rk : κ) : Matrix (R × I) I ℂ :=
      fun ra i => if rk.1 = ra.1 then V rk.1 (i,ra.2) rk.2 else 0
    have hG (r : R) : p2mGram K r = J r := by
      ext ⟨i,a⟩ ⟨j,b⟩
      rw [p2mGram_entry, Fintype.sum_prod_type, ← hV r, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      calc
        _ = ∑ s : R, if s = r then
            ∑ k : I × I, V r (i,a) k * star (V r (j,b) k) else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases h : s = r <;> simp [h, K]
        _ = _ := by simp
    let N : WildeQIT.QChannel I (R × I) :=
      { ι := κ
        K := K
        complete := by
          ext i j
          rw [← p2mGram_trace]
          simp_rw [hG]
          rw [hTrace]
          simp [Matrix.one_apply, eq_comm] }
    exact ⟨N, fun r X => (p2mGram_action N r X).trans (congrArg (fun A => MUT_choiAction A X) (hG r))⟩
  · rintro ⟨N, hN⟩
    have hG (r : R) : p2mGram N.K r = J r := by
      ext ⟨i,a⟩ ⟨j,b⟩
      have h := (p2mGram_action N r (Matrix.single i j 1)).symm.trans (hN r _)
      have he := congrArg (fun A : Matrix I I ℂ => A a b) h
      simpa only [p2mChoi_unit] using he
    constructor
    · intro r
      rw [← hG]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    · ext i j
      simp_rw [← hG]
      rw [p2mGram_trace, N.complete]
      simp [Matrix.one_apply, eq_comm]
