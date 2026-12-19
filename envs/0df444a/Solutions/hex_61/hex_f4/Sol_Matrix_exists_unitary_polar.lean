-- Prove2me | solution 1 for Matrix.exists_unitary_polar
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:15.683766+00:00
-- url     : https://prove2.me/submissions/16e25cf3-813c-469e-ba61-95a6523b7076

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section

section
/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix

/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/

scoped[ComplexOrder] attribute [instance] RCLike.instOrderClosed

/-! ### 2. Partial traces and rank-one PSD matrices -/

namespace Matrix

variable {X Q I : Type*} [Fintype X] [Fintype Q] [Fintype I]

end Matrix

/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/

namespace MatrixMap

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

end MatrixMap

/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

end HermitianMat

/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem inner_toEuclideanLin_conjTranspose (M : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) :
    inner ℂ (Matrix.toEuclideanLin M x) y = inner ℂ x (Matrix.toEuclideanLin Mᴴ y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', Pi.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
end Matrix
end

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution (A : Matrix n n ℂ) :
    ∃ V : Matrix.unitaryGroup n ℂ, A = V.val * CFC.sqrt (Aᴴ * A) := by
  classical
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hP : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := fun i => hP.eigenvalues_nonneg i
  let sig : n → ℝ := fun i => Real.sqrt (lam i)
  let s : Finset n := Finset.univ.filter fun i => 0 < sig i
  let eA : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanLin A
  let img : s → EuclideanSpace ℂ n := fun i => (sig i.1 : ℂ)⁻¹ • eA (b i.1)
  have h_eA_inner : ∀ i j, inner ℂ (eA (b i)) (eA (b j)) =
      if i = j then (lam i : ℂ) else 0 := by
    intro i j
    have hadj : inner ℂ (eA (b i)) (eA (b j)) =
        inner ℂ (b i) (Matrix.toEuclideanLin (Aᴴ * A) (b j)) := by
      rw [show eA = Matrix.toEuclideanLin A from rfl, inner_toEuclideanLin_conjTranspose]
      congr 1
      ext k
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hadj]
    have heig : Matrix.toEuclideanLin (Aᴴ * A) (b j) = (lam j : ℂ) • b j := by
      ext k
      have h1 := congrFun (hH.mulVec_eigenvectorBasis j) k
      simpa [b, lam, Matrix.toLpLin_apply] using h1
    rw [heig, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with h
    · subst h; simp
    · simp
  have himg_orth : Orthonormal ℂ img := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [img, inner_smul_left, inner_smul_right, h_eA_inner]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < sig i.1 := (Finset.mem_filter.mp i.2).2
      have hne : (sig i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
      have hsq : (sig i.1 : ℂ) * (sig i.1 : ℂ) = (lam i.1 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hlam i.1)
      rw [← hsq]
      field_simp [hne]
    · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hval, hij]
  let S : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ (Set.range img)
  have hcard_S : Module.finrank ℂ S = s.card := by
    have hli := himg_orth.linearIndependent
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  let S_perp := Sᗮ
  have hcard_tot : Module.finrank ℂ S + Module.finrank ℂ S_perp = Fintype.card n := by
    rw [Submodule.finrank_add_finrank_orthogonal S, finrank_euclideanSpace]
  have hcard_compl : (Finset.univ \ s).card = Module.finrank ℂ S_perp := by
    have h1 := Finset.card_sdiff_add_card_inter Finset.univ s
    rw [Finset.univ_inter, Finset.card_univ] at h1
    omega
  let bPerp := stdOrthonormalBasis ℂ S_perp
  let eCompl : (Fin (Module.finrank ℂ S_perp)) ≃ {i : n // i ∉ s} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← hcard_compl]
      symm
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp)
  let w : n → EuclideanSpace ℂ n := fun i =>
    if hi : i ∈ s then img ⟨i, hi⟩
    else (bPerp (eCompl.symm ⟨i, hi⟩) : EuclideanSpace ℂ n)
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp only [w, hi, hj, ↓reduceDIte]
      have := orthonormal_iff_ite.mp himg_orth ⟨i, hi⟩ ⟨j, hj⟩
      simpa [Subtype.ext_iff] using this
    · simp only [w, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hne]
      have hmem1 : img ⟨i, hi⟩ ∈ S := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hmem2 : (bPerp (eCompl.symm ⟨j, hj⟩) : EuclideanSpace ℂ n) ∈ Sᗮ :=
        (bPerp (eCompl.symm ⟨j, hj⟩)).2
      exact Submodule.inner_right_of_mem_orthogonal hmem1 hmem2
    · simp only [w, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [if_neg hne]
      have hmem1 : (bPerp (eCompl.symm ⟨i, hi⟩) : EuclideanSpace ℂ n) ∈ Sᗮ :=
        (bPerp (eCompl.symm ⟨i, hi⟩)).2
      have hmem2 : img ⟨j, hj⟩ ∈ S := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      exact Submodule.inner_left_of_mem_orthogonal hmem2 hmem1
    · simp only [w, hi, hj, ↓reduceDIte]
      have := orthonormal_iff_ite.mp bPerp.orthonormal (eCompl.symm ⟨i, hi⟩) (eCompl.symm ⟨j, hj⟩)
      simpa [eCompl.symm.injective.eq_iff, Subtype.ext_iff] using this
  let bw := OrthonormalBasis.mkOfOrthogonalEqBot hw_orth (by
    have hsp : Submodule.span ℂ (Set.range w) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hw_orth.linearIndependent, finrank_euclideanSpace])
    rw [hsp, Submodule.top_orthogonal_eq_bot])
  let Ulin : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n := b.repr.trans bw.repr.symm
  let Vmat : Matrix n n ℂ := Matrix.toEuclideanLin.symm Ulin.toLinearMap
  have hVapply : ∀ z, Matrix.toEuclideanLin Vmat z = Ulin z := fun z => by
    simp [Vmat]
  have hVunit : Vmat ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Vmatᴴ * Vmat = 1
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext; intro x
    apply ext_inner_left ℂ; intro y
    have hmul : Matrix.toEuclideanLin (Vmatᴴ * Vmat) x =
        Matrix.toEuclideanLin Vmatᴴ (Matrix.toEuclideanLin Vmat x) := by
      ext k
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, ← inner_toEuclideanLin_conjTranspose, hVapply, hVapply, Ulin.inner_map_map]
    simp
  refine ⟨⟨Vmat, hVunit⟩, ?_⟩
  apply Matrix.toEuclideanLin.injective
  apply b.toBasis.ext; intro i
  have hUb : Ulin (b i) = w i := by
    simp [Ulin, bw, OrthonormalBasis.mkOfOrthogonalEqBot]
  have hsqrt_eq : CFC.sqrt (Aᴴ * A) = hH.cfc Real.sqrt := by
    have h1 : 0 ≤ Aᴴ * A := hP.nonneg
    have h2 : 0 ≤ hH.cfc Real.sqrt := by
      rw [Matrix.nonneg_iff_posSemidef]
      unfold Matrix.IsHermitian.cfc
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      have hd : (Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hH.eigenvalues : n → ℂ)).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun k => by
          simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
          exact_mod_cast Real.sqrt_nonneg (hH.eigenvalues k)
      exact hd.mul_mul_conjTranspose_same _
    apply (CFC.sqrt_eq_iff _ _ h1 h2).mpr
    have hU1 : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 := hH.eigenvectorUnitary.property.1
    have hmul_cfc : hH.cfc Real.sqrt * hH.cfc Real.sqrt = hH.cfc (fun x => Real.sqrt x * Real.sqrt x) := by
      unfold Matrix.IsHermitian.cfc
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      calc
        (hH.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hH.eigenvalues) *
            (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          ((hH.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hH.eigenvalues) *
            (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
          (hH.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hH.eigenvalues) *
            ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hH.eigenvalues) *
            (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (hH.eigenvectorUnitary : Matrix n n ℂ) *
            (Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hH.eigenvalues) *
              Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hH.eigenvalues)) *
            (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; ext k; simp [Function.comp_def, Complex.ofReal_mul]
    rw [hmul_cfc]
    nth_rw 2 [hH.spectral_theorem]
    unfold Matrix.IsHermitian.cfc
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    congr 2; congr 1; ext k
    simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    rw [Real.mul_self_sqrt (hlam k)]
  have hsqrt_b : Matrix.toEuclideanLin (CFC.sqrt (Aᴴ * A)) (b i) = (sig i : ℂ) • b i := by
    rw [hsqrt_eq]
    have hU_col : ∀ k, (hH.eigenvectorUnitary : Matrix n n ℂ) k i = (b i).ofLp k := fun _ => rfl
    have hU_orth : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ (b i).ofLp =
        Pi.single i (1 : ℂ) := by
      ext j
      have h1 := congrFun (congrFun hH.eigenvectorUnitary.property.1 j) i
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hU_col,
        Pi.single_apply, eq_comm] using h1
    ext k
    change ((hH.cfc Real.sqrt) *ᵥ (b i).ofLp) k = (sig i : ℂ) * (b i).ofLp k
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_orth]
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      Function.comp_def, mul_comm, lam, sig, b]
  have hmul : Matrix.toEuclideanLin (Vmat * CFC.sqrt (Aᴴ * A)) (b i) =
      Matrix.toEuclideanLin Vmat (Matrix.toEuclideanLin (CFC.sqrt (Aᴴ * A)) (b i)) := by
    ext k
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  change Matrix.toEuclideanLin A (b i) = Matrix.toEuclideanLin (Vmat * CFC.sqrt (Aᴴ * A)) (b i)
  rw [hmul, hsqrt_b, map_smul, hVapply, hUb]
  change eA (b i) = (sig i : ℂ) • w i
  by_cases hi : i ∈ s
  · have hpos : 0 < sig i := (Finset.mem_filter.mp hi).2
    have hne : (sig i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [w, hi, ↓reduceDIte, img, smul_smul, mul_inv_cancel₀ hne, one_smul]
  · have hsig0 : sig i = 0 := by
      have hnot : ¬ 0 < sig i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact le_antisymm (not_lt.mp hnot) (Real.sqrt_nonneg _)
    have hlam0 : lam i = 0 := by
      have := Real.mul_self_sqrt (hlam i)
      simpa [sig, hsig0] using this.symm
    have hnorm0 : ‖eA (b i)‖ ^ 2 = 0 := by
      have h := h_eA_inner i i
      simp only [↓reduceIte, hlam0, Complex.ofReal_zero] at h
      have hre := congrArg Complex.re h
      rw [inner_self_eq_norm_sq_to_K] at hre
      simpa [← Complex.ofReal_pow] using hre
    have he0 : eA (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    simp [he0, hsig0]
