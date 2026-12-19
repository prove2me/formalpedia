-- Prove2me | solution 1 for RennerSymIndep.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-18T16:00:04.915511+00:00
-- url     : https://prove2.me/submissions/7dfd39fe-1ff4-4d16-b437-bb6b3e6360ac

import Mathlib
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace

set_option autoImplicit false

open scoped Matrix ComplexOrder
open RennerSymIndep

private lemma permMatrix_mul_apply {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (π : Equiv.Perm (Fin N)) (A : Matrix (Fin N → I) (Fin N → I) ℂ) (x y : Fin N → I) :
    (permMatrix (I := I) π * A) x y = A (x ∘ π) y := by
  simp [Matrix.mul_apply, permMatrix]

private lemma mul_conjTranspose_permMatrix_apply {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (π : Equiv.Perm (Fin N)) (A : Matrix (Fin N → I) (Fin N → I) ℂ) (x y : Fin N → I) :
    (A * (permMatrix (I := I) π)ᴴ) x y = A x (y ∘ π) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix]

private lemma permMatrix_conjTranspose_mul_self {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (π : Equiv.Perm (Fin N)) :
    (permMatrix (I := I) π)ᴴ * permMatrix (I := I) π = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.one_apply]
  have h : ∀ z : Fin N → I,
      (star (if x = z ∘ ⇑π then (1 : ℂ) else 0)) * (if y = z ∘ ⇑π then 1 else 0) =
      if z = x ∘ ⇑π⁻¹ then (if x = y then 1 else 0) else 0 := by
    intro z
    by_cases hxz : z = x ∘ ⇑π⁻¹
    · subst hxz
      have hx : x = (x ∘ ⇑π⁻¹) ∘ ⇑π := by
        ext i; simp
      rw [if_pos rfl, if_pos hx, ← hx]
      by_cases hxy : x = y
      · simp [hxy]
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]
    · have hx : x ≠ z ∘ ⇑π := by
        intro h
        apply hxz
        ext i
        have := congr_fun h (π⁻¹ i)
        simpa using this.symm
      rw [if_neg hx, if_neg hxz]
      simp
  simp_rw [h]
  simp

private lemma toEuclideanLin_mul_apply {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (u : EuclideanSpace ℂ J) :
    Matrix.toEuclideanLin (A * B) u = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B u) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]

private lemma mem_symSubspace_iff {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (Ψ : EuclideanSpace ℂ (Fin N → I)) :
    Ψ ∈ symSubspace I N ↔ ∀ (π : Equiv.Perm (Fin N)) (x : Fin N → I),
      Ψ.ofLp (x ∘ π) = Ψ.ofLp x := by
  simp only [symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply, permLin]
  constructor
  · intro h π x
    have hπ := congr_arg (fun v : EuclideanSpace ℂ (Fin N → I) => v.ofLp x) (h π)
    simpa [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, permMatrix] using hπ
  · intro h π
    apply WithLp.ofLp_injective 2
    ext x
    simpa [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, permMatrix] using h π x

private lemma posSemidef_exists_sqrt {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix J J ℂ, S.PosSemidef ∧ S * S = A := by
  let hH := hA.isHermitian
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  let d : J → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let D : Matrix J J ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  let S : Matrix J J ℂ := U * D * Uᴴ
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.le_def]
    exact ⟨Real.sqrt_nonneg _, rfl⟩
  have hS_psd : S.PosSemidef := by
    simpa [S, Matrix.conjTranspose_conjTranspose] using hD_psd.conjTranspose_mul_mul_same Uᴴ
  have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, d]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  have hS_sq : S * S = A := by
    calc S * S = U * D * (Uᴴ * U) * D * Uᴴ := by simp [S, Matrix.mul_assoc]
      _ = U * D * 1 * D * Uᴴ := by rw [hU1]
      _ = U * (D * D) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by rw [hD_sq]
      _ = A := by
          have hspec := hH.spectral_theorem
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hspec.symm
  exact ⟨S, hS_psd, hS_sq⟩

private lemma posSemidef_eq_of_sq_eq {J : Type*} [Fintype J] [DecidableEq J]
    {A B : Matrix J J ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hsq : A * A = B * B) :
    A = B := by
  let eA := hA.isHermitian.eigenvectorBasis
  let eB := hB.isHermitian.eigenvectorBasis
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  have ha_nonneg : ∀ i, 0 ≤ a i := hA.eigenvalues_nonneg
  have hb_nonneg : ∀ j, 0 ≤ b j := hB.eigenvalues_nonneg
  have hAe : ∀ i, Matrix.toEuclideanLin A (eA i) = (a i : ℂ) • eA i := by
    intro i
    have h := hA.isHermitian.mulVec_eigenvectorBasis i
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin_apply] using h
  have hBe : ∀ j, Matrix.toEuclideanLin B (eB j) = (b j : ℂ) • eB j := by
    intro j
    have h := hB.isHermitian.mulVec_eigenvectorBasis j
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin_apply] using h
  have hA_sym : ∀ u v : EuclideanSpace ℂ J,
      @inner ℂ _ _ (Matrix.toEuclideanLin A u) v = @inner ℂ _ _ u (Matrix.toEuclideanLin A v) := by
    intro u v
    exact (Matrix.isHermitian_iff_isSymmetric.mp hA.isHermitian) u v
  have hB_sym : ∀ u v : EuclideanSpace ℂ J,
      @inner ℂ _ _ (Matrix.toEuclideanLin B u) v = @inner ℂ _ _ u (Matrix.toEuclideanLin B v) := by
    intro u v
    exact (Matrix.isHermitian_iff_isSymmetric.mp hB.isHermitian) u v
  have hinner_eq : ∀ i j,
      @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin A (eB j)) =
      @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin B (eB j)) := by
    intro i j
    have hsq_inner :
        ((a i : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) =
        ((b j : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) := by
      have h1 : @inner ℂ _ _ (Matrix.toEuclideanLin (A * A) (eA i)) (eB j) =
          ((a i : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) := by
        rw [toEuclideanLin_mul_apply, hAe i, map_smul, hAe i, smul_smul, inner_smul_left]
        simp [sq]
      have h2 : @inner ℂ _ _ (Matrix.toEuclideanLin (B * B) (eA i)) (eB j) =
          ((b j : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) := by
        rw [toEuclideanLin_mul_apply, hB_sym, hB_sym, hBe j, map_smul, hBe j, smul_smul,
          inner_smul_right]
        simp [sq]
      rw [← h1, hsq, h2]
    have hdiff : ((a i : ℂ) ^ 2 - (b j : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) = 0 := by
      linear_combination hsq_inner
    have hlin : ((a i : ℂ) - (b j : ℂ)) * @inner ℂ _ _ (eA i) (eB j) = 0 := by
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · have hsq_r : (a i) ^ 2 = (b j) ^ 2 := by
          have h1 : ((a i ^ 2 - b j ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h0
          have h2 : a i ^ 2 - b j ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
          linarith
        have hab : a i = b j := by
          nlinarith [ha_nonneg i, hb_nonneg j]
        simp [hab]
      · simp [h0]
    have hL : @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin A (eB j)) =
        (a i : ℂ) * @inner ℂ _ _ (eA i) (eB j) := by
      rw [← hA_sym, hAe i, inner_smul_left]
      simp
    have hR : @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin B (eB j)) =
        (b j : ℂ) * @inner ℂ _ _ (eA i) (eB j) := by
      rw [hBe j, inner_smul_right]
    rw [hL, hR]
    linear_combination hlin
  have hlin_eq : Matrix.toEuclideanLin A = Matrix.toEuclideanLin B := by
    apply eB.toBasis.ext
    intro j
    apply ext_inner_left ℂ
    intro u
    rw [← eA.sum_repr' u]
    simp only [sum_inner, inner_smul_left, OrthonormalBasis.coe_toBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner_eq i j]
  exact Matrix.toEuclideanLin.injective hlin_eq

private lemma rank_vecMulVec_self {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → ℂ) (hv : v ≠ 0) :
    (Matrix.vecMulVec v (star v)).rank = 1 := by
  have hrange : LinearMap.range (Matrix.vecMulVec v (star v)).mulVecLin =
      Submodule.span ℂ {v} := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      have hmw : (Matrix.vecMulVec v (star v)).mulVecLin w = (star v ⬝ᵥ w) • v := by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
          Finset.mul_sum, mul_comm, mul_left_comm]
      rw [hmw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    · rw [Submodule.span_singleton_le_iff_mem]
      have hdot : star v ⬝ᵥ v ≠ 0 := by
        intro h0
        apply hv
        ext i
        have hre : (star v ⬝ᵥ v).re = 0 := by rw [h0]; simp
        have hsum : ∑ j : J, Complex.normSq (v j) = 0 := by
          simpa [dotProduct, Complex.mul_conj, mul_comm] using hre
        have hi : Complex.normSq (v i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (v j)).mp hsum i
            (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp hi
      refine ⟨(star v ⬝ᵥ v)⁻¹ • v, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply]
      have hfact : ∑ j : J, v i * star (v j) * ((∑ x : J, star (v x) * v x)⁻¹ * v j) =
          v i * ((∑ x : J, star (v x) * v x)⁻¹ * ∑ x : J, star (v x) * v x) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hfact]
      have hdot' : ∑ x : J, star (v x) * v x ≠ 0 := by
        simpa [dotProduct, Pi.star_apply] using hdot
      rw [inv_mul_cancel₀ hdot', mul_one]
  rw [Matrix.rank, hrange, finrank_span_singleton hv]

theorem solution {I : Type*} [Fintype I] [DecidableEq I] (N : ℕ)
    (ρ : Matrix (Fin N → I) (Fin N → I) ℂ) (hρ : ρ.PosSemidef)
    (hsym : ∀ π : Equiv.Perm (Fin N), permMatrix π * ρ * (permMatrix π)ᴴ = ρ) :
    ∃ Ψ : EuclideanSpace ℂ (Fin N → I × I), Ψ ∈ symSubspace (I × I) N ∧
      ρ = ptraceK N (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)) ∧
      (ρ ≠ 0 → (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).rank = 1) := by
  obtain ⟨S, hS_psd, hS_sq⟩ := posSemidef_exists_sqrt hρ
  have hS_herm : Sᴴ = S := hS_psd.isHermitian
  have hS_sym : ∀ π : Equiv.Perm (Fin N), permMatrix (I := I) π * S * (permMatrix (I := I) π)ᴴ = S := by
    intro π
    let U : Matrix (Fin N → I) (Fin N → I) ℂ := permMatrix (I := I) π
    have hU_psd : (U * S * Uᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using hS_psd.conjTranspose_mul_mul_same Uᴴ
    have hU_sq : (U * S * Uᴴ) * (U * S * Uᴴ) = S * S := by
      calc (U * S * Uᴴ) * (U * S * Uᴴ)
          = U * S * (Uᴴ * U) * S * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * S * 1 * S * Uᴴ := by rw [permMatrix_conjTranspose_mul_self π]
        _ = U * (S * S) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * ρ * Uᴴ := by rw [hS_sq]
        _ = ρ := hsym π
        _ = S * S := hS_sq.symm
    exact posSemidef_eq_of_sq_eq hU_psd hS_psd hU_sq
  let Ψ : EuclideanSpace ℂ (Fin N → I × I) :=
    WithLp.toLp 2 fun w => S (Prod.fst ∘ w) (Prod.snd ∘ w)
  have hΨ_sym : Ψ ∈ symSubspace (I × I) N := by
    rw [mem_symSubspace_iff]
    intro π w
    have hπ := congr_fun (congr_fun (hS_sym π) (Prod.fst ∘ w)) (Prod.snd ∘ w)
    rw [mul_conjTranspose_permMatrix_apply, permMatrix_mul_apply] at hπ
    exact hπ
  have hptrace : ρ = ptraceK N (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)) := by
    ext x y
    simp only [ptraceK, Matrix.vecMulVec_apply, Pi.star_apply, Ψ]
    have h1 : ∑ z : Fin N → I,
        S (Prod.fst ∘ fun i => (x i, z i)) (Prod.snd ∘ fun i => (x i, z i)) *
        star (S (Prod.fst ∘ fun i => (y i, z i)) (Prod.snd ∘ fun i => (y i, z i))) =
        (S * Sᴴ) x y := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Function.comp_def]
    rw [h1, hS_herm, hS_sq]
  refine ⟨Ψ, hΨ_sym, hptrace, ?_⟩
  intro hρ_ne
  have hΨ_ne : Ψ.ofLp ≠ 0 := by
    intro h0
    apply hρ_ne
    rw [hptrace, h0]
    ext x y
    simp [ptraceK, Matrix.vecMulVec_apply]
  exact rank_vecMulVec_self Ψ.ofLp hΨ_ne
