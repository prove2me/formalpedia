-- Prove2me | solution 1 for RennerKoenig.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T06:01:38.719402+00:00
-- url     : https://prove2.me/submissions/7157db40-c3ba-4c7a-b670-5e261b2217fb


import Definitions.hex_cd.hex_36.Def_RennerKoenig_tr
import Theorems.hex_c4.hex_c6.Thm_DerivativeChainContinuation_exists_unitary_triangular

open Matrix Complex RennerKoenig
open scoped Matrix ComplexConjugate InnerProductSpace

private theorem tr_eq_linear_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (A : H →L[ℂ] H) :
    tr A = LinearMap.trace ℂ H (A : H →ₗ[ℂ] H) := by
  classical
  let I := (Classical.choose (exists_hilbertBasis ℂ H) : Set H)
  let b : HilbertBasis I ℂ H := chosenBasis H
  letI : Finite I :=
    Cardinal.lt_aleph0_iff_finite.mp b.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
  letI : Fintype I := Fintype.ofFinite _
  rw [LinearMap.trace_eq_sum_inner _ b.toOrthonormalBasis]
  change (∑' i : I, inner ℂ (b i) (A (b i))) = _
  rw [tsum_fintype]
  simp [HilbertBasis.coe_toOrthonormalBasis]

private theorem star_mul_diag {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ((Tᴴ * T) i i).re = ∑ j, ‖T j i‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem mul_star_diag {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ((T * Tᴴ) i i).re = ∑ j, ‖T i j‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.re_sum,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem diagonal_of_triangular_normal {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (ht : T.IsUpperTriangular) (hn : T * Tᴴ = Tᴴ * T) :
    ∀ i j, i ≠ j → T i j = 0 := by
  intro i
  refine (wellFounded_lt (α := Fin n)).induction
    (C := fun i => ∀ j : Fin n, i ≠ j → T i j = 0) i ?_
  intro i ih
  ·
    have hi := congrArg (fun U : Matrix (Fin n) (Fin n) ℂ => (U i i).re) hn
    rw [mul_star_diag, star_mul_diag] at hi
    have hcol : (∑ j, ‖T j i‖ ^ 2) = ‖T i i‖ ^ 2 := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [ih j hlt i hj, norm_zero, zero_pow (by decide)]
        · rw [ht hgt, norm_zero, zero_pow (by decide)]
      · simp
    rw [hcol, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)] at hi
    intro j hj
    have hz : (∑ k ∈ Finset.univ.erase i, ‖T i k‖ ^ 2) = 0 := by linarith
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖T i k‖)).mp hz j
      (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
    exact norm_eq_zero.mp (by nlinarith only [he])

private theorem tri_energy {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (ht : T.IsUpperTriangular) :
    ((T.charpoly.roots.map (fun l => ‖l‖ ^ 2)).sum ≤ (T * Tᴴ).trace.re) ∧
      (((T.charpoly.roots.map (fun l => ‖l‖ ^ 2)).sum = (T * Tᴴ).trace.re) ↔
        T * Tᴴ = Tᴴ * T) := by
  classical
  let d := (Finset.univ : Finset (Fin n)).val.map (fun i => T i i)
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (T i i))) =
      (d.map (fun z => Polynomial.X - Polynomial.C z)).prod := by
    simp [d, Finset.prod, Multiset.map_map, Function.comp_def]
  have hroots : (T.charpoly.roots.map (fun l => ‖l‖ ^ 2)).sum = ∑ i, ‖T i i‖ ^ 2 := by
    rw [Matrix.charpoly_of_isUpperTriangular T ht, hprod, Polynomial.roots_multiset_prod_X_sub_C]
    simp [d, Finset.sum, Multiset.map_map, Function.comp_def]
  let rest (i : Fin n) := ∑ j ∈ Finset.univ.erase i, ‖T i j‖ ^ 2
  have hrest (i : Fin n) : 0 ≤ rest i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have htrace : (T * Tᴴ).trace.re = (∑ i, rest i) + (∑ i, ‖T i i‖ ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, mul_star_diag]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm)
  rw [hroots, htrace]
  have hnonneg : 0 ≤ ∑ i, rest i := Finset.sum_nonneg (fun i _ => hrest i)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have hz : (∑ i, rest i) = 0 := by linarith
    have hzero (i j : Fin n) (hij : i ≠ j) : T i j = 0 := by
      have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hrest i)).mp hz i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖T i j‖)).mp hr j
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      exact norm_eq_zero.mp (by nlinarith only [hj])
    have hd : T = Matrix.diagonal (fun i => T i i) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [Matrix.diagonal_apply_ne _ hij, hzero i j hij]
    conv in T * Tᴴ => rw [hd]
    rw [hd]
    simp [Matrix.diagonal_mul_diagonal, mul_comm]
  · intro hn
    have hzero := diagonal_of_triangular_normal T ht hn
    have h : ∀ i, rest i = 0 := by
      intro i
      apply Finset.sum_eq_zero
      intro j hj
      rw [hzero i j (Finset.ne_of_mem_erase hj).symm, norm_zero, zero_pow (by decide)]
    simp [h]

private theorem matrix_schur {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ((B.charpoly.roots.map (fun l => ‖l‖ ^ 2)).sum ≤ (B * Bᴴ).trace.re) ∧
      (((B.charpoly.roots.map (fun l => ‖l‖ ^ 2)).sum = (B * Bᴴ).trace.re) ↔
        B * Bᴴ = Bᴴ * B) := by
  obtain ⟨U, hU, ht⟩ := DerivativeChainContinuation.exists_unitary_triangular n B
  have hU₁ : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hU₂ : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  let T := Uᴴ * B * U
  have hp : T.charpoly = B.charpoly := by
    dsimp [T]
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, hU₁, one_mul]
  have hstar : Tᴴ = Uᴴ * Bᴴ * U := by
    simp [T, Matrix.conjTranspose_mul, mul_assoc]
  have hconj (X Y : Matrix (Fin n) (Fin n) ℂ) :
      (Uᴴ * X * U) * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
    calc
      _ = Uᴴ * X * (U * Uᴴ) * Y * U := by noncomm_ring
      _ = _ := by rw [hU₁, mul_one, mul_assoc Uᴴ]
  have hleft : T * Tᴴ = Uᴴ * (B * Bᴴ) * U := by rw [hstar]; exact hconj _ _
  have hright : Tᴴ * T = Uᴴ * (Bᴴ * B) * U := by rw [hstar]; exact hconj _ _
  have htr : (T * Tᴴ).trace = (B * Bᴴ).trace := by
    rw [hleft, Matrix.trace_mul_comm, ← mul_assoc, hU₁, one_mul]
  have hunconj (X : Matrix (Fin n) (Fin n) ℂ) : U * (Uᴴ * X * U) * Uᴴ = X := by
    calc
      _ = (U * Uᴴ) * X * (U * Uᴴ) := by noncomm_ring
      _ = X := by rw [hU₁, one_mul, mul_one]
  have hnormal : T * Tᴴ = Tᴴ * T ↔ B * Bᴴ = Bᴴ * B := by
    rw [hleft, hright]
    exact ⟨fun h => by simpa only [hunconj] using congrArg (fun X => U * X * Uᴴ) h,
      fun h => by rw [h]⟩
  simpa only [hp, htr, hnormal] using tri_energy T ht

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (A : H →L[ℂ] H) :
    ((A : H →ₗ[ℂ] H).charpoly.roots.map (fun l => ‖l‖ ^ 2)).sum ≤ (tr (A * ContinuousLinearMap.adjoint A)).re ∧ (((A : H →ₗ[ℂ] H).charpoly.roots.map (fun l => ‖l‖ ^ 2)).sum = (tr (A * ContinuousLinearMap.adjoint A)).re ↔ A * ContinuousLinearMap.adjoint A = ContinuousLinearMap.adjoint A * A) := by
  classical
  let b := stdOrthonormalBasis ℂ H
  let e := LinearMap.toMatrixOrthonormal b
  let B := e (A : H →ₗ[ℂ] H)
  have hA : e (A.adjoint : H →ₗ[ℂ] H) = Bᴴ := by
    change e (star (A : H →ₗ[ℂ] H)) = Bᴴ
    rw [map_star, Matrix.star_eq_conjTranspose]
  have hprod : e ((A * A.adjoint : H →L[ℂ] H) : H →ₗ[ℂ] H) = B * Bᴴ := by
    change e ((A : H →ₗ[ℂ] H) * (A.adjoint : H →ₗ[ℂ] H)) = _
    rw [map_mul, hA]
  have hprod' : e ((A.adjoint * A : H →L[ℂ] H) : H →ₗ[ℂ] H) = Bᴴ * B := by
    change e ((A.adjoint : H →ₗ[ℂ] H) * (A : H →ₗ[ℂ] H)) = _
    rw [map_mul, hA]
  have hp : B.charpoly = (A : H →ₗ[ℂ] H).charpoly :=
    LinearMap.charpoly_toMatrix (A : H →ₗ[ℂ] H) b.toBasis
  have htr : (B * Bᴴ).trace = tr (A * A.adjoint) := by
    rw [← hprod, tr_eq_linear_trace, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
    rfl
  have hn : B * Bᴴ = Bᴴ * B ↔ A * A.adjoint = A.adjoint * A := by
    rw [← hprod, ← hprod']
    constructor
    · intro h
      ext x
      exact DFunLike.congr_fun (e.injective h) x
    · intro h
      rw [h]
  simpa only [hp, htr, hn] using matrix_schur B

