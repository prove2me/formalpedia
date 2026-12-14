-- Prove2me | solution 1 for RennerSymIndep.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:47:03.804741+00:00
-- url     : https://prove2.me/submissions/96a579b8-044c-42b1-b906-de181c2206c6

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_2d.hex_5e.Def_RennerSymIndep_Twirl

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix ComplexOrder
open MeasureTheory

open RennerSymIndep

namespace P2M_bd021341

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma tensorPow_mul (U V : Matrix I I ℂ) (n : ℕ) :
    tensorPow (U * V) n = tensorPow U n * tensorPow V n := by
  ext x z
  simp only [tensorPow, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

lemma tensorPow_one (n : ℕ) : tensorPow (1 : Matrix I I ℂ) n = 1 := by
  ext x y
  simp only [tensorPow, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra h'
      push_neg at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma tensorPow_conjTranspose (U : Matrix I I ℂ) (n : ℕ) :
    tensorPow Uᴴ n = (tensorPow U n)ᴴ := by
  ext x y
  simp only [tensorPow, Matrix.conjTranspose_apply]
  rw [star_prod]

lemma tensorPow_perm (U : Matrix I I ℂ) {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n → I) :
    tensorPow U n (x ∘ π) (y ∘ π) = tensorPow U n x y := by
  simp only [tensorPow, Function.comp]
  exact Equiv.prod_comp π (fun k => U (x k) (y k))

/-- symmetric functions on `Fin n → I`. -/
def IsSymFun {n : ℕ} (ψ : (Fin n → I) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → I), ψ (x ∘ π) = ψ x

lemma permMatrix_mulVec {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → I) → ℂ)
    (x : Fin n → I) : (permMatrix π *ᵥ f) x = f (x ∘ π) := by
  simp [permMatrix, Matrix.mulVec, dotProduct]

lemma mem_symSubspace_iff {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → I)) :
    ψ ∈ symSubspace I n ↔ IsSymFun (I := I) ψ.ofLp := by
  simp only [symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply,
    IsSymFun]
  apply forall_congr'; intro π
  constructor
  · intro h x
    have := congrArg (fun φ : EuclideanSpace ℂ (Fin n → I) => φ.ofLp x) h
    simpa [permLin, Matrix.toLpLin_apply, permMatrix_mulVec] using this
  · intro h
    ext x
    simp [permLin, Matrix.toLpLin_apply, permMatrix_mulVec, h]

lemma toEuclideanLin_symProj (n : ℕ) :
    Matrix.toEuclideanLin (symProj I n) =
      ((symSubspace I n).starProjection : EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] _) := by
  simp [symProj]

lemma symProj_mulVec (n : ℕ) (f : (Fin n → I) → ℂ) :
    symProj I n *ᵥ f = ((symSubspace I n).starProjection (WithLp.toLp 2 f)).ofLp := by
  have := congrArg (fun L : EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] _ => (L (WithLp.toLp 2 f)).ofLp)
    (toEuclideanLin_symProj (I := I) n)
  simpa [Matrix.toLpLin_apply] using this

lemma symProj_mulVec_isSym (n : ℕ) (f : (Fin n → I) → ℂ) :
    IsSymFun (symProj I n *ᵥ f) := by
  rw [symProj_mulVec]
  exact (mem_symSubspace_iff _).1 (Submodule.starProjection_apply_mem _ _)

lemma symProj_mulVec_of_isSym (n : ℕ) (f : (Fin n → I) → ℂ) (hf : IsSymFun f) :
    symProj I n *ᵥ f = f := by
  rw [symProj_mulVec]
  have hmem : WithLp.toLp 2 f ∈ symSubspace I n := (mem_symSubspace_iff _).2 hf
  rw [Submodule.starProjection_eq_self_iff.2 hmem]

lemma symProj_isHermitian (n : ℕ) : (symProj I n).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_symProj]
  exact Submodule.starProjection_isSymmetric _

lemma mulVec_isSym {n : ℕ} (T : Matrix (Fin n → I) (Fin n → I) ℂ)
    (hT : ∀ (π : Equiv.Perm (Fin n)) x y, T (x ∘ π) (y ∘ π) = T x y)
    (f : (Fin n → I) → ℂ) (hf : IsSymFun f) : IsSymFun (T *ᵥ f) := by
  intro π x
  simp only [Matrix.mulVec, dotProduct]
  refine (Fintype.sum_bijective (fun y : Fin n → I => y ∘ π) ?_ _ _ ?_).symm
  · refine ⟨fun a b hab => ?_, fun b => ⟨b ∘ π.symm, ?_⟩⟩
    · funext k
      have := congrFun hab (π.symm k)
      simpa using this
    · funext k; simp
  · intro y
    rw [hT π x y, hf π y]

lemma symProj_comm {n : ℕ} (T : Matrix (Fin n → I) (Fin n → I) ℂ)
    (hT : ∀ (π : Equiv.Perm (Fin n)) x y, T (x ∘ π) (y ∘ π) = T x y) :
    T * symProj I n = symProj I n * T := by
  set P := symProj I n with hPdef
  have key : ∀ S : Matrix (Fin n → I) (Fin n → I) ℂ,
      (∀ (π : Equiv.Perm (Fin n)) x y, S (x ∘ π) (y ∘ π) = S x y) → P * S * P = S * P := by
    intro S hS
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact symProj_mulVec_of_isSym n _ (mulVec_isSym S hS _ (symProj_mulVec_isSym n v))
  have h1 := key T hT
  have hTH : ∀ (π : Equiv.Perm (Fin n)) x y, Tᴴ (x ∘ π) (y ∘ π) = Tᴴ x y := by
    intro π x y
    simp only [Matrix.conjTranspose_apply, hT]
  have h2 := key Tᴴ hTH
  have hPH : Pᴴ = P := symProj_isHermitian n
  have h3 : P * T * P = P * T := by
    have := congrArg Matrix.conjTranspose h2
    simpa [Matrix.conjTranspose_mul, hPH, Matrix.mul_assoc] using this
  rw [← h1, h3]

lemma trace_symProj (n : ℕ) :
    (symProj I n).trace = (Module.finrank ℂ (symSubspace I n) : ℂ) := by
  set K := symSubspace I n
  set p : EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → I) :=
    (K.starProjection : EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → I)) with hp
  have hidem : IsIdempotentElem p := by
    rw [IsIdempotentElem]
    ext1 v
    simp only [p, Module.End.mul_apply, ContinuousLinearMap.coe_coe]
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem K v)
  have hproj := LinearMap.IsIdempotentElem.isProj_range p hidem
  have h1 := hproj.trace
  rw [show LinearMap.range p = K from Submodule.range_starProjection K] at h1
  rw [← h1, LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin n → I) ℂ).toBasis]
  congr 1

section Integral

variable [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]

lemma norm_tensorPow_le_one (U : Matrix.unitaryGroup I ℂ) {n : ℕ} (x y : Fin n → I) :
    ‖tensorPow (U : Matrix I I ℂ) n x y‖ ≤ 1 := by
  simp only [tensorPow, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun k _ => entry_norm_bound_of_unitary U.2 _ _)

lemma norm_tensorPow_star_le_one (U : Matrix.unitaryGroup I ℂ) {n : ℕ} (x y : Fin n → I) :
    ‖tensorPow (U : Matrix I I ℂ)ᴴ n x y‖ ≤ 1 := by
  rw [tensorPow_conjTranspose, Matrix.conjTranspose_apply, norm_star]
  exact norm_tensorPow_le_one U y x

lemma continuous_tensorPow_entry {n : ℕ} (x y : Fin n → I) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => tensorPow (U : Matrix I I ℂ) n x y) := by
  simp only [tensorPow]
  exact continuous_finset_prod _ (fun k _ => continuous_subtype_val.matrix_elem _ _)

lemma continuous_tensorPow_star_entry {n : ℕ} (x y : Fin n → I) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => tensorPow (U : Matrix I I ℂ)ᴴ n x y) := by
  simp only [tensorPow_conjTranspose, Matrix.conjTranspose_apply]
  exact (continuous_tensorPow_entry y x).star

/-- The integrand. -/
noncomputable def twF {n : ℕ} (A : Matrix (Fin n → I) (Fin n → I) ℂ)
    (U : Matrix.unitaryGroup I ℂ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  tensorPow (U : Matrix I I ℂ) n * A * tensorPow (U : Matrix I I ℂ)ᴴ n

lemma integrable_twF (μ : Measure (Matrix.unitaryGroup I ℂ)) [IsFiniteMeasure μ] {n : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (x z : Fin n → I) :
    Integrable (fun U => twF A U x z) μ := by
  refine Integrable.of_bound ?_ (∑ w, ∑ y, ‖A y w‖) (ae_of_all _ fun U => ?_)
  · apply Continuous.aestronglyMeasurable
    simp only [twF, Matrix.mul_apply]
    exact continuous_finset_sum _ (fun w _ => (continuous_finset_sum _ (fun y _ =>
      (continuous_tensorPow_entry x y).mul continuous_const)).mul
        (continuous_tensorPow_star_entry w z))
  · simp only [twF, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_tensorPow_star_le_one U w z)).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_tensorPow_le_one U x y)

end Integral

lemma integrable_mul_mul {G : Type*} [MeasurableSpace G] (μ : Measure G) {ι : Type*} [Fintype ι]
    (B C : Matrix ι ι ℂ) (F : G → Matrix ι ι ℂ) (hF : ∀ x z, Integrable (fun U => F U x z) μ)
    (x z : ι) : Integrable (fun U => (B * F U * C) x z) μ := by
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun w _ =>
    (integrable_finsetSum _ fun y _ => (hF y w).const_mul _).mul_const _

lemma matIntegral_mul_mul {G : Type*} [MeasurableSpace G] (μ : Measure G) {ι : Type*} [Fintype ι]
    (B C : Matrix ι ι ℂ) (F : G → Matrix ι ι ℂ) (hF : ∀ x z, Integrable (fun U => F U x z) μ) :
    matIntegral μ (fun U => B * F U * C) = B * matIntegral μ F * C := by
  ext x z
  simp only [matIntegral, Matrix.mul_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_mul_const, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul]
    · intro y _; exact (hF y w).const_mul _
  · intro w _
    exact (integrable_finsetSum _ fun y _ => (hF y w).const_mul _).mul_const _

lemma trace_matIntegral {G : Type*} [MeasurableSpace G] (μ : Measure G) {ι : Type*} [Fintype ι]
    (F : G → Matrix ι ι ℂ) (hF : ∀ x z, Integrable (fun U => F U x z) μ) :
    (matIntegral μ F).trace = ∫ U, (F U).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, matIntegral]
  rw [integral_finsetSum]
  intro x _; exact hF x x

section Haar

variable [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]

lemma tensorPow_star_mul_self (V : Matrix.unitaryGroup I ℂ) (n : ℕ) :
    tensorPow (V : Matrix I I ℂ)ᴴ n * tensorPow (V : Matrix I I ℂ) n = 1 := by
  rw [← tensorPow_mul, ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self V,
    tensorPow_one]

lemma conj_matIntegral (μ : Measure (Matrix.unitaryGroup I ℂ)) (hμ : IsNormalizedHaar μ) {n : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (V : Matrix.unitaryGroup I ℂ) :
    tensorPow (V : Matrix I I ℂ) n * matIntegral μ (twF A) * tensorPow (V : Matrix I I ℂ)ᴴ n =
      matIntegral μ (twF A) := by
  haveI := hμ.1
  haveI := hμ.2
  rw [← matIntegral_mul_mul μ _ _ _ (integrable_twF μ A)]
  have h : ∀ U : Matrix.unitaryGroup I ℂ, tensorPow (V : Matrix I I ℂ) n * twF A U *
      tensorPow (V : Matrix I I ℂ)ᴴ n = twF A (V * U) := by
    intro U
    simp only [twF, Submonoid.coe_mul, Matrix.conjTranspose_mul, tensorPow_mul, Matrix.mul_assoc]
  simp_rw [h]
  ext x z
  simp only [matIntegral]
  exact integral_mul_left_eq_self (fun U => twF A U x z) V

lemma comm_matIntegral (μ : Measure (Matrix.unitaryGroup I ℂ)) (hμ : IsNormalizedHaar μ) {n : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (V : Matrix.unitaryGroup I ℂ) :
    tensorPow (V : Matrix I I ℂ) n * matIntegral μ (twF A) =
      matIntegral μ (twF A) * tensorPow (V : Matrix I I ℂ) n := by
  calc tensorPow (V : Matrix I I ℂ) n * matIntegral μ (twF A)
      = tensorPow (V : Matrix I I ℂ) n * matIntegral μ (twF A) *
          (tensorPow (V : Matrix I I ℂ)ᴴ n * tensorPow (V : Matrix I I ℂ) n) := by
        rw [tensorPow_star_mul_self, Matrix.mul_one]
    _ = (tensorPow (V : Matrix I I ℂ) n * matIntegral μ (twF A) *
          tensorPow (V : Matrix I I ℂ)ᴴ n) * tensorPow (V : Matrix I I ℂ) n := by
        simp only [Matrix.mul_assoc]
    _ = matIntegral μ (twF A) * tensorPow (V : Matrix I I ℂ) n := by
        rw [conj_matIntegral μ hμ A V]

lemma tensorPow_diagonal (d : I → ℂ) (n : ℕ) :
    tensorPow (Matrix.diagonal d) n = Matrix.diagonal (fun x : Fin n → I => ∏ k, d (x k)) := by
  ext x y
  simp only [tensorPow, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra h'
      push_neg at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma weight_zero (μ : Measure (Matrix.unitaryGroup I ℂ)) (hμ : IsNormalizedHaar μ) {n : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (i₀ : I) (x : Fin n → I) (hx : x ≠ fun _ => i₀) :
    matIntegral μ (twF A) x (fun _ => i₀) = 0 := by
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n + 1)) with hζ
  have hprim : IsPrimitiveRoot ζ (n + 1) := Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  have hnorm : ‖ζ‖ = 1 := hprim.norm'_eq_one (by omega)
  set d : I → ℂ := fun i => if i = i₀ then ζ else 1 with hd
  have hD : Matrix.diagonal d ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    simp only [hd, Pi.star_apply]
    split_ifs
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
    · simp
  have hcomm := comm_matIntegral μ hμ A ⟨Matrix.diagonal d, hD⟩
  simp only [tensorPow_diagonal] at hcomm
  have hentry := congrFun (congrFun hcomm x) (fun _ => i₀)
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
  have hprod : ∀ y : Fin n → I, ∏ k, d (y k) = ζ ^ (Finset.univ.filter (fun k => y k = i₀)).card := by
    intro y
    simp only [hd]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod, hprod] at hentry
  have hcard_c : (Finset.univ.filter (fun k : Fin n => (fun _ : Fin n => i₀) k = i₀)).card = n := by
    simp
  have hcard_x : (Finset.univ.filter (fun k : Fin n => x k = i₀)).card < n := by
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ i₀ := by
      by_contra h'
      push_neg at h'
      exact hx (funext h')
    calc (Finset.univ.filter (fun k : Fin n => x k = i₀)).card
        < (Finset.univ : Finset (Fin n)).card := by
          apply Finset.card_lt_card
          exact Finset.filter_ssubset.2 ⟨k, Finset.mem_univ k, hk⟩
      _ = n := by simp
  rw [hcard_c] at hentry
  have hne : ζ ^ (Finset.univ.filter (fun k : Fin n => x k = i₀)).card ≠ ζ ^ n := by
    intro h
    have := hprim.pow_inj (by omega) (by omega) h
    omega
  have : (ζ ^ (Finset.univ.filter (fun k : Fin n => x k = i₀)).card - ζ ^ n) *
      matIntegral μ (twF A) x (fun _ => i₀) = 0 := by
    rw [sub_mul, hentry]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · exact h

end Haar

lemma exists_unitary_col (i₀ : I) (w : EuclideanSpace ℂ I) (hw : ‖w‖ = 1) :
    ∃ V : Matrix.unitaryGroup I ℂ, ∀ i, (V : Matrix I I ℂ) i i₀ = w i := by
  have hv : Orthonormal ℂ (({i₀} : Set I).domRestrict (fun _ : I => w)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    simp [inner_self_eq_norm_sq_to_K, hw]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ I) (ι := I) (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun I ℂ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _⟩, fun i => ?_⟩
  simp [Module.Basis.toMatrix_apply, hb i₀ rfl]


lemma poly_lemma {n : ℕ} (a : (Fin n → I) → ℂ) (ha : ∀ v : I → ℂ, ∑ y, a y * ∏ k, v (y k) = 0)
    (ψ : (Fin n → I) → ℂ) (hψ : IsSymFun ψ) : ∑ y, a y * ψ y = 0 := by
  classical
  set τ : (Fin n → I) → (I →₀ ℕ) := fun y => ∑ k, Finsupp.single (y k) 1 with hτ
  have hX : ∀ y : Fin n → I, (∏ k, MvPolynomial.X (y k) : MvPolynomial I ℂ) =
      MvPolynomial.monomial (τ y) 1 := by
    intro y
    rw [hτ, MvPolynomial.monomial_sum_one]
    rfl
  set Q : MvPolynomial I ℂ := ∑ y, MvPolynomial.C (a y) * ∏ k, MvPolynomial.X (y k) with hQ
  have hQ0 : Q = 0 := by
    apply MvPolynomial.funext
    intro v
    simp only [hQ, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero]
    exact ha v
  have hcoeff : ∀ m : I →₀ ℕ, ∑ y ∈ Finset.univ.filter (fun y => τ y = m), a y = 0 := by
    intro m
    have := congrArg (MvPolynomial.coeff m) hQ0
    simp only [hQ, MvPolynomial.coeff_sum, hX, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_filter]
    exact this
  have hτapp : ∀ (y : Fin n → I) (i : I), τ y i = (Finset.univ.filter (fun k => y k = i)).card := by
    intro y i
    simp only [hτ, Finset.sum_apply', Finsupp.single_apply]
    rw [Finset.sum_boole]
    simp
  have htype : ∀ y y' : Fin n → I, τ y = τ y' → ψ y = ψ y' := by
    intro y y' h
    have hcard : ∀ i, Fintype.card {k // y' k = i} = Fintype.card {k // y k = i} := by
      intro i
      rw [Fintype.card_subtype, Fintype.card_subtype, ← hτapp, ← hτapp, h]
    let e : ∀ i, {k // y' k = i} ≃ {k // y k = i} := fun i => Fintype.equivOfCardEq (hcard i)
    let π : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv e
    have hπ : ∀ k, y (π k) = y' k := fun k => Equiv.ofFiberEquiv_map e k
    have : y' = y ∘ π := funext fun k => (hπ k).symm
    rw [this, hψ π y]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image τ) (g := τ)
    (fun y _ => Finset.mem_image_of_mem τ (Finset.mem_univ y))]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hm
  rw [Finset.sum_congr rfl (fun y hy => by rw [htype y y₀ (Finset.mem_filter.1 hy).2])]
  rw [← Finset.sum_mul, hcoeff, zero_mul]

lemma sum_sub_delta {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ℂ) (c : ℂ) (x : ι) :
    ∑ y, (f y - c * if y = x then 1 else 0) * g y = ∑ y, f y * g y - c * g x := by
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_ite_eq']
  simp

lemma sum_sub_delta' {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ℂ) (c : ℂ) (x : ι) :
    ∑ y, (f y - c * if y = x then 1 else 0) * g y = 0 ↔ ∑ y, f y * g y = c * g x := by
  rw [sum_sub_delta, sub_eq_zero]

section Main

variable [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]

lemma main_identity (μ : Measure (Matrix.unitaryGroup I ℂ)) (hμ : IsNormalizedHaar μ) {n : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) :
    ∃ c₀ : ℂ, ∀ (x : Fin n → I) (v : I → ℂ),
      ∑ y, matIntegral μ (twF A) x y * ∏ k, v (y k) = c₀ * ∏ k, v (x k) := by
  set M := matIntegral μ (twF A) with hM
  rcases n with _ | m
  · refine ⟨M default default, fun x v => ?_⟩
    have hx : x = default := Subsingleton.elim _ _
    subst hx
    simp
  · rcases isEmpty_or_nonempty I with hI | hI
    · exact ⟨0, fun x v => (IsEmpty.false (x 0)).elim⟩
    · obtain ⟨i₀⟩ := hI
      set c : Fin (m + 1) → I := fun _ => i₀ with hc
      refine ⟨M c c, fun x v => ?_⟩
      have step1 : ∀ V : Matrix.unitaryGroup I ℂ,
          ∑ y, M x y * ∏ k, (V : Matrix I I ℂ) (y k) i₀ =
            M c c * ∏ k, (V : Matrix I I ℂ) (x k) i₀ := by
        intro V
        have h := congrFun (congrFun (comm_matIntegral μ hμ A V) x) c
        simp only [Matrix.mul_apply] at h
        rw [Finset.sum_eq_single c (fun y _ hy => mul_eq_zero_of_right _ (weight_zero μ hμ A i₀ y hy))
          (fun h => absurd (Finset.mem_univ c) h)] at h
        simp only [tensorPow, hc] at h
        rw [← h, mul_comm]
      have step2 : ∀ w : EuclideanSpace ℂ I, ‖w‖ = 1 →
          ∑ y, M x y * ∏ k, w (y k) = M c c * ∏ k, w (x k) := by
        intro w hw
        obtain ⟨V, hV⟩ := exists_unitary_col i₀ w hw
        have := step1 V
        simp only [hV] at this
        exact this
      by_cases hv : v = 0
      · subst hv
        have h0 : ∀ y : Fin (m + 1) → I, ∏ k, (0 : I → ℂ) (y k) = 0 :=
          fun y => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) rfl
        simp only [h0, mul_zero, Finset.sum_const_zero]
      · set ve : EuclideanSpace ℂ I := WithLp.toLp 2 v with hve
        have hr : ‖ve‖ ≠ 0 := by
          rw [norm_ne_zero_iff]
          intro h
          apply hv
          have := congrArg WithLp.ofLp h
          simpa [ve] using this
        set r : ℂ := ((‖ve‖ : ℝ) : ℂ) with hr_def
        have hr0 : r ≠ 0 := by simpa [r] using hr
        set w : EuclideanSpace ℂ I := r⁻¹ • ve with hw_def
        have hw : ‖w‖ = 1 := by
          simp only [w, norm_smul, norm_inv, r, Complex.norm_real, Real.norm_eq_abs, abs_norm]
          field_simp
        have hwi : ∀ i, w i = r⁻¹ * v i := fun i => by simp [w, ve]
        have h := step2 w hw
        simp only [hwi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin] at h
        have hs : (r⁻¹) ^ (m + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hr0)
        have h' : (r⁻¹) ^ (m + 1) * (∑ y, M x y * ∏ k, v (y k)) =
            (r⁻¹) ^ (m + 1) * (M c c * ∏ k, v (x k)) := by
          calc (r⁻¹) ^ (m + 1) * (∑ y, M x y * ∏ k, v (y k))
              = ∑ y, M x y * ((r⁻¹) ^ (m + 1) * ∏ k, v (y k)) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
            _ = M c c * ((r⁻¹) ^ (m + 1) * ∏ k, v (x k)) := h
            _ = (r⁻¹) ^ (m + 1) * (M c c * ∏ k, v (x k)) := by ring
        exact mul_left_cancel₀ hs h'

end Main

end P2M_bd021341

open P2M_bd021341 in
theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (μ : Measure (Matrix.unitaryGroup I ℂ)) (hμ : IsNormalizedHaar μ) (n : ℕ)
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (hA : (symProj I n * A).trace ≠ 0) :
    let Γ : Matrix (Fin n → I) (Fin n → I) ℂ :=
      ((Module.finrank ℂ (symSubspace I n) : ℂ) / (symProj I n * A).trace) •
        matIntegral μ fun U =>
          tensorPow (U : Matrix I I ℂ) n * A * tensorPow (U : Matrix I I ℂ)ᴴ n
    Γ * symProj I n = symProj I n := by
  intro Γ
  haveI := hμ.1
  set P := symProj I n with hP
  set M := matIntegral μ (twF A) with hM
  have hΓ : Γ = ((Module.finrank ℂ (symSubspace I n) : ℂ) / (P * A).trace) • M := rfl
  obtain ⟨c₀, hc₀⟩ := main_identity μ hμ A
  have hMP : M * P = c₀ • P := by
    ext x z
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hsym : IsSymFun (fun y => P y z) := by
      have := symProj_mulVec_isSym n (Pi.single z 1)
      rw [Matrix.mulVec_single_one] at this
      exact this
    have key := poly_lemma (fun y => M x y - c₀ * if y = x then 1 else 0) ?_ (fun y => P y z) hsym
    · exact (sum_sub_delta' (fun y => M x y) (fun y => P y z) c₀ x).1 key
    · intro v
      exact (sum_sub_delta' (fun y => M x y) (fun y => ∏ k, v (y k)) c₀ x).2 (hc₀ x v)
  have hpt : ∀ U : Matrix.unitaryGroup I ℂ, (1 * twF A U * P).trace = (P * A).trace := by
    intro U
    have hcomm : tensorPow (U : Matrix I I ℂ) n * P = P * tensorPow (U : Matrix I I ℂ) n :=
      symProj_comm _ (fun π x y => tensorPow_perm _ π x y)
    have hUU := tensorPow_star_mul_self U n
    calc (1 * twF A U * P).trace
        = ((tensorPow (U : Matrix I I ℂ) n * A) *
            (tensorPow (U : Matrix I I ℂ)ᴴ n * P)).trace := by
          simp only [twF, Matrix.one_mul, Matrix.mul_assoc]
      _ = ((tensorPow (U : Matrix I I ℂ)ᴴ n * P) *
            (tensorPow (U : Matrix I I ℂ) n * A)).trace := Matrix.trace_mul_comm _ _
      _ = ((tensorPow (U : Matrix I I ℂ)ᴴ n * (P * tensorPow (U : Matrix I I ℂ) n)) * A).trace := by
          simp only [Matrix.mul_assoc]
      _ = (P * A).trace := by
          rw [← hcomm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have htr : (M * P).trace = (P * A).trace := by
    have h1 : M * P = matIntegral μ (fun U => 1 * twF A U * P) := by
      rw [matIntegral_mul_mul μ _ _ _ (integrable_twF μ A), Matrix.one_mul]
    rw [h1, trace_matIntegral μ _ (integrable_mul_mul μ _ _ _ (integrable_twF μ A))]
    simp only [hpt]
    simp
  have hPtr : P.trace = (Module.finrank ℂ (symSubspace I n) : ℂ) := trace_symProj (I := I) n
  rw [hMP, Matrix.trace_smul, hPtr, smul_eq_mul] at htr
  rw [hΓ, Matrix.smul_mul, hMP, smul_smul]
  have hd : (Module.finrank ℂ (symSubspace I n) : ℂ) ≠ 0 := by
    intro h; apply hA; rw [← htr, h, mul_zero]
  have hc : c₀ ≠ 0 := by
    intro h; apply hA; rw [← htr, h, zero_mul]
  have : (Module.finrank ℂ (symSubspace I n) : ℂ) / (P * A).trace * c₀ = 1 := by
    rw [← htr]; field_simp
  rw [this, one_smul]
