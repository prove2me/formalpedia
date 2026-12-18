-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:42:36.934853+00:00
-- url     : https://prove2.me/submissions/1c813a71-265b-40ea-86ea-e35f39046a32

import Mathlib
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Theorems.hex_cd.hex_60.Thm_QuantumCycleColoring_FourColor_lemma_4_2

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Kronecker ComplexOrder
open QuantumCycleColoring.FourColor
open Matrix

namespace QuantumCycleColoring.FourColor.L51

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The projection matrix acts as the orthogonal projection. -/
lemma projMat_mulVec (U : Submodule ℂ (EuclideanSpace ℂ m)) (x : m → ℂ) :
    projMat U *ᵥ x = (U.starProjection (WithLp.toLp 2 x)).ofLp := by
  have hx : (WithLp.toLp 2 x : EuclideanSpace ℂ m) = ∑ j, x j • EuclideanSpace.single j 1 := by
    ext i
    simp [Pi.single_apply]
  rw [hx, map_sum]
  funext i
  simp only [projMat, Matrix.mulVec, dotProduct, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma projMat_col (U : Submodule ℂ (EuclideanSpace ℂ m)) (j : m) :
    (fun i => projMat U i j) = (U.starProjection (EuclideanSpace.single j 1)).ofLp := by
  funext i
  rfl

lemma projMat_herm (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U)ᴴ = projMat U := by
  ext i j
  simp only [Matrix.conjTranspose_apply, projMat]
  have h := U.inner_starProjection_left_eq_right (EuclideanSpace.single i (1 : ℂ))
    (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul] at h
  rw [← h]
  simp

lemma projMat_idem (U : Submodule ℂ (EuclideanSpace ℂ m)) : projMat U * projMat U = projMat U := by
  ext i j
  have h := congrFun (projMat_mulVec U (fun i => projMat U i j)) i
  simp only [Matrix.mulVec, dotProduct] at h
  rw [Matrix.mul_apply, h]
  have : (WithLp.toLp 2 (fun i => projMat U i j) : EuclideanSpace ℂ m) =
      U.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]
  rfl

lemma projMat_mul_of_orth (V W : Submodule ℂ (EuclideanSpace ℂ m)) (h : V ⟂ W) :
    projMat V * projMat W = 0 := by
  ext i j
  have h1 := congrFun (projMat_mulVec V (fun i => projMat W i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1]
  have : (WithLp.toLp 2 (fun i => projMat W i j) : EuclideanSpace ℂ m) =
      W.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, (Submodule.starProjection_apply_eq_zero_iff V).mpr]
  · rfl
  · exact h.symm (W.starProjection_apply_mem _)

lemma projMat_mul_self_of_mem (U : Submodule ℂ (EuclideanSpace ℂ m)) (N : Matrix m m ℂ)
    (hN : ∀ j, (WithLp.toLp 2 (fun i => N i j) : EuclideanSpace ℂ m) ∈ U) :
    projMat U * N = N := by
  ext i j
  have h1 := congrFun (projMat_mulVec U (fun i => N i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1, Submodule.starProjection_eq_self_iff.mpr (hN j)]

lemma projMat_psd (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U).PosSemidef := by
  have h : projMat U = (projMat U)ᴴ * projMat U := by
    rw [projMat_herm, projMat_idem]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _


lemma trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1

lemma conjM_psd {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (conjM A).PosSemidef := by
  have h : conjM A = Aᵀ := by
    ext i j
    simp only [conjM, Matrix.map_apply, Matrix.transpose_apply]
    exact hA.1.apply j i
  rw [h]
  exact hA.transpose

lemma conjM_mul {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    conjM (A * B) = conjM A * conjM B := by
  ext i j
  simp [conjM, Matrix.mul_apply, map_sum]

lemma conjM_one {n : Type} [Fintype n] [DecidableEq n] : conjM (1 : Matrix n n ℂ) = 1 := by
  ext i j
  simp [conjM, Matrix.one_apply]

lemma conjM_herm {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : Aᴴ = A) :
    (conjM A)ᴴ = conjM A := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.conjTranspose_apply] at this
  simp only [conjM, Matrix.conjTranspose_apply, Matrix.map_apply, this]

lemma trace_conjM {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    (conjM A).trace = star A.trace := by
  simp [conjM, Matrix.trace, map_sum]

variable {d : Type} [Fintype d] [DecidableEq d]

lemma kron_mulVec_vec (A B X : Matrix d d ℂ) :
    (A ⊗ₖ conjM B) *ᵥ vecM X = vecM (A * X * Bᴴ) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, vecM,
    conjM, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma frob_eq_zero {n : Type} [Fintype n] (X : Matrix n n ℂ) (h : frobNorm X ^ 2 = 0) : X = 0 := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X i j‖ ^ 2))).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X i j‖ ^ 2))).mp h1 j (Finset.mem_univ _)
  simpa using h2

lemma trace_self_mul (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) :
    (Λ * Λ).trace.re = frobNorm Λ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0]
  conv_lhs => rw [show Λ * Λ = Λ * Λᴴ by rw [hΛh]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]


/-! ### Additional facts for the equality case -/

lemma psd_mul_eq_zero {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : (A * B).trace.re = 0) : A * B = 0 := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  have hterm : ∀ i, (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    intro i
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h
  have hnn : ∀ i, 0 ≤ (A * vecMulVec (v i) (star (v i))).trace.re := fun i => by
    rw [hterm]; exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h
  rw [hv, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : star (v i) ⬝ᵥ (A *ᵥ v i) = 0 := by
    have h1 := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))
    have h2 := hz i (Finset.mem_univ _)
    rw [hterm] at h2
    apply Complex.ext
    · simpa using h2
    · simpa using h1.2.symm
  have h3 : A *ᵥ v i = 0 := (hA.dotProduct_mulVec_zero_iff (v i)).mp h0
  rw [Matrix.mul_vecMulVec, h3]
  ext p q
  simp

lemma ctm_tr_eq_zero {n : Type} [Fintype n] (X : Matrix n n ℂ)
    (h : (Xᴴ * X).trace.re = 0) : X = 0 := by
  have h1 : (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1] at h
  ext a b
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j i‖ ^ 2))).mp h b (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j b‖ ^ 2))).mp h2 a (Finset.mem_univ _)
  simpa using h3

lemma projMat_orth (U : Submodule ℂ (EuclideanSpace ℂ m)) : projMat Uᗮ = 1 - projMat U := by
  ext i j
  simp only [projMat, Submodule.starProjection_orthogonal_val, Matrix.sub_apply, Matrix.one_apply,
    WithLp.ofLp_sub, Pi.sub_apply]
  simp [EuclideanSpace.single_apply, eq_comm]


lemma idem_herm {n : Type} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ) (hidem : E * E = E)
    (hD : (1 - Eᴴ * E).PosSemidef) : Eᴴ = E := by
  set D := 1 - Eᴴ * E with hDdef
  have hEE : Eᴴ * Eᴴ = Eᴴ := by rw [← Matrix.conjTranspose_mul, hidem]
  have h0 : Eᴴ * D * E = 0 := by
    rw [hDdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc Eᴴ (Eᴴ * E) E,
      Matrix.mul_assoc Eᴴ E E, hidem, ← Matrix.mul_assoc Eᴴ Eᴴ E, hEE, sub_self]
  have hEEh : (E * Eᴴ).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self Eᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at this
  have h1 : D * (E * Eᴴ) = 0 := by
    apply psd_mul_eq_zero D (E * Eᴴ) hD hEEh
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h0]
    simp
  have h2 : D * E = 0 := by
    have h3 : ((D * E)ᴴ)ᴴ * (D * E)ᴴ = D * (E * Eᴴ) * D := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hD.1.eq]
      simp only [Matrix.mul_assoc]
    have h4 : (D * E)ᴴ = 0 := by
      apply ctm_tr_eq_zero
      rw [h3, h1, Matrix.zero_mul]
      simp
    have := congrArg Matrix.conjTranspose h4
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have h5 : E = Eᴴ * E := by
    have : D * E = E - Eᴴ * E := by
      rw [hDdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hidem]
    rw [this] at h2
    exact sub_eq_zero.mp h2
  calc Eᴴ = (Eᴴ * E)ᴴ := by rw [← h5]
    _ = Eᴴ * E := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = E := h5.symm

section sqrt
open scoped MatrixOrder

lemma commute_of_sq {n : Type} [Fintype n] [DecidableEq n] (Λ Pi : Matrix n n ℂ)
    (hΛ : Λ.PosSemidef) (h : Pi * (Λ * Λ) = (Λ * Λ) * Pi) : Pi * Λ = Λ * Pi := by
  have h0 : (0 : Matrix n n ℂ) ≤ Λ := Matrix.nonneg_iff_posSemidef.mpr hΛ
  have hc : Commute (Λ * Λ) Pi := h.symm
  have := hc.cfc_nnreal NNReal.sqrt
  rw [← CFC.sqrt_eq_cfc, CFC.sqrt_mul_self Λ h0] at this
  exact this.eq.symm

end sqrt


lemma mem_of_commute (U : Submodule ℂ (EuclideanSpace ℂ m)) (M : Matrix m m ℂ)
    (hM : projMat U * M = M * projMat U) (v : EuclideanSpace ℂ m) (hv : v ∈ U) :
    Matrix.toEuclideanLin M v ∈ U := by
  rw [← Submodule.starProjection_eq_self_iff]
  have hv' : U.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  have h1 := projMat_mulVec U (M *ᵥ v.ofLp)
  have h2 := projMat_mulVec U v.ofLp
  rw [WithLp.toLp_ofLp, hv'] at h2
  rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, h2] at h1
  simp only [Matrix.toEuclideanLin_apply]
  have h3 := congrArg (WithLp.toLp 2) h1
  rw [WithLp.toLp_ofLp] at h3
  exact h3.symm

lemma map_eq_of_commute (Λ : Matrix m m ℂ) (hdet : IsUnit Λ.det)
    (U : Submodule ℂ (EuclideanSpace ℂ m)) (hc : projMat U * Λ = Λ * projMat U) :
    U.map (Matrix.toEuclideanLin Λ) = U := by
  have hc' : projMat U * Λ⁻¹ = Λ⁻¹ * projMat U := by
    calc projMat U * Λ⁻¹ = Λ⁻¹ * (Λ * projMat U) * Λ⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = Λ⁻¹ * (projMat U * Λ) * Λ⁻¹ := by rw [hc]
      _ = Λ⁻¹ * projMat U := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_of_commute U Λ hc v hv
  · intro hx
    refine ⟨Matrix.toEuclideanLin Λ⁻¹ x, mem_of_commute U Λ⁻¹ hc' x hx, ?_⟩
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]


lemma projMat_mulVec_mem (U : Submodule ℂ (EuclideanSpace ℂ m)) (x : EuclideanSpace ℂ m)
    (hx : x ∈ U) : projMat U *ᵥ x.ofLp = x.ofLp := by
  rw [projMat_mulVec, WithLp.toLp_ofLp, Submodule.starProjection_eq_self_iff.mpr hx]

lemma inner_zero_of_fixed {n : Type} [Fintype n] (E : Matrix n n ℂ) (hEh : Eᴴ = E)
    (a : EuclideanSpace ℂ n) (ha : E *ᵥ a.ofLp = 0) (g : n → ℂ) (hg : E *ᵥ g = g) :
    inner ℂ a (WithLp.toLp 2 g : EuclideanSpace ℂ n) = 0 := by
  have h1 : inner ℂ a (WithLp.toLp 2 g : EuclideanSpace ℂ n) = star a.ofLp ⬝ᵥ g := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1, ← hg, Matrix.dotProduct_mulVec, ← hEh, ← Matrix.star_mulVec, ha, star_zero,
    zero_dotProduct]

lemma projMat_cut (V : Submodule ℂ (EuclideanSpace ℂ d)) :
    projMat (cutSpace V) = projMat V ⊗ₖ conjM (projMat Vᗮ) := by
  set E : Matrix (d × d) (d × d) ℂ := projMat V ⊗ₖ conjM (projMat Vᗮ) with hEdef
  have hEh : Eᴴ = E := by
    rw [hEdef, Matrix.conjTranspose_kronecker, projMat_herm, conjM_herm _ (projMat_herm _)]
  have hEE : E * E = E := by
    rw [hEdef, ← Matrix.mul_kronecker_mul, projMat_idem, ← conjM_mul, projMat_idem]
  -- the generators are fixed
  have hgen : ∀ x ∈ V, ∀ y ∈ Vᗮ,
      E *ᵥ (fun p : d × d => x p.1 * star (y p.2)) = (fun p => x p.1 * star (y p.2)) := by
    intro x hx y hy
    have h1 := kron_mulVec_vec (projMat V) (projMat Vᗮ) (vecMulVec x.ofLp (star y.ofLp))
    have h2 : projMat V * vecMulVec x.ofLp (star y.ofLp) * (projMat Vᗮ)ᴴ =
        vecMulVec x.ofLp (star y.ofLp) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
        projMat_mulVec_mem V x hx, projMat_mulVec_mem Vᗮ y hy]
    rw [h2] at h1
    exact h1
  -- the columns of `E` are in the cut space
  have hmem : ∀ u : d × d → ℂ, (WithLp.toLp 2 (E *ᵥ u) : EuclideanSpace ℂ (d × d)) ∈ cutSpace V := by
    intro u
    have hu : u = ∑ k, u k • Pi.single k 1 := by
      ext p
      simp [Pi.single_apply]
    rw [hu, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, WithLp.toLp_sum, WithLp.toLp_smul]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨V.starProjection (EuclideanSpace.single k.1 1),
      V.starProjection_apply_mem _, Vᗮ.starProjection (EuclideanSpace.single k.2 1),
      Vᗮ.starProjection_apply_mem _, ?_⟩
    congr 1
    funext p
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hEdef, Matrix.kroneckerMap_apply, conjM,
      Matrix.map_apply]
    rfl
  ext p q
  have key : (cutSpace V).starProjection (EuclideanSpace.single q 1) =
      WithLp.toLp 2 (E *ᵥ (EuclideanSpace.single q (1 : ℂ)).ofLp) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem _)
    intro w hw
    have hfix : E *ᵥ (EuclideanSpace.single q (1 : ℂ) -
        WithLp.toLp 2 (E *ᵥ (EuclideanSpace.single q (1 : ℂ)).ofLp)).ofLp = 0 := by
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hEE, sub_self]
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      exact inner_zero_of_fixed E hEh _ hfix _ (hgen x hx y hy)
    | zero => exact inner_zero_right _
    | add w1 w2 _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul c w _ h => rw [inner_smul_right, h, mul_zero]
  have := congrArg (fun v : EuclideanSpace ℂ (d × d) => v p) key
  simp only at this
  rw [projMat, this]
  simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [EuclideanSpace.single_apply, hb]
  · simp


lemma dot_vec (u w a : d → ℂ) :
    star (vecM (vecMulVec u (star w))) ⬝ᵥ vecM (vecMulVec a (star w)) =
      (star u ⬝ᵥ a) * (star w ⬝ᵥ w) := by
  simp only [dotProduct, vecM, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma dot_conj {n : Type} [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

end QuantumCycleColoring.FourColor.L51

open QuantumCycleColoring.FourColor.L51

theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1) (hΛpos : Λ.PosDef)
    (hm : mass Λ P = 1 / 4) (hE : energy Λ P = 0) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ d),
      P = projMat (cutSpace U) ∧
      (Matrix.trace (Λ * Λ * projMat U) = 1 / 2 ∧ Matrix.trace (Λ * Λ * projMat Uᗮ) = 1 / 2) ∧
      (U.map (Matrix.toEuclideanLin Λ) = U ∧ Uᗮ.map (Matrix.toEuclideanLin Λ) = Uᗮ) := by
  have hΛ := hΛpos.posSemidef
  have hΛh : Λᴴ = Λ := hΛ.1
  obtain ⟨hform, K, M, hdec⟩ := QuantumCycleColoring.FourColor.lemma_4_2 P hP Λ hΛ
  have hE2 := hform K M hdec
  -- zero energy: all the products vanish
  have hzero : ∀ k l, Λ * M k * Λ * M l * Λ = 0 := by
    intro k l
    have hsum : ∑ k, ∑ l, frobNorm (Λ * M k * Λ * M l * Λ) ^ 2 = 0 := by rw [← hE2, hE]
    have hnn : ∀ k l, 0 ≤ frobNorm (Λ * M k * Λ * M l * Λ) ^ 2 := fun _ _ => sq_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ =>
      hnn k l)).mp hsum k (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn k l)).mp h1 l (Finset.mem_univ _)
    exact frob_eq_zero _ h2
  have hdet : IsUnit Λ.det := (Matrix.isUnit_iff_isUnit_det Λ).mp hΛpos.isUnit
  have hNN : ∀ k l, (Λ * M k) * (Λ * M l) = 0 := by
    intro k l
    calc (Λ * M k) * (Λ * M l) = (Λ * M k * Λ * M l * Λ) * Λ⁻¹ := by
          rw [Matrix.mul_assoc (Λ * M k * Λ * M l), Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero k l, Matrix.zero_mul]
  set N : Fin K → Matrix d d ℂ := fun k => Λ * M k with hNdef
  -- the column and row spaces
  set V : Submodule ℂ (EuclideanSpace ℂ d) :=
    ⨆ k, LinearMap.range (Matrix.toEuclideanLin (N k)) with hVdef
  set W : Submodule ℂ (EuclideanSpace ℂ d) :=
    ⨆ k, LinearMap.range (Matrix.toEuclideanLin (N k)ᴴ) with hWdef
  have hcol : ∀ (X : Matrix d d ℂ) (j : d), (WithLp.toLp 2 (fun i => X i j) : EuclideanSpace ℂ d) =
      Matrix.toEuclideanLin X (EuclideanSpace.single j 1) := by
    intro X j
    ext i
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcolV : ∀ k j, (WithLp.toLp 2 (fun i => N k i j) : EuclideanSpace ℂ d) ∈ V := by
    intro k j
    rw [hcol]
    exact (le_iSup (fun k => LinearMap.range (Matrix.toEuclideanLin (N k))) k)
      (LinearMap.mem_range_self _ _)
  have hcolW : ∀ k j, (WithLp.toLp 2 (fun i => (N k)ᴴ i j) : EuclideanSpace ℂ d) ∈ W := by
    intro k j
    rw [hcol]
    exact (le_iSup (fun k => LinearMap.range (Matrix.toEuclideanLin (N k)ᴴ)) k)
      (LinearMap.mem_range_self _ _)
  have hVW : V ⟂ W := by
    rw [hVdef, hWdef, Submodule.isOrtho_iSup_left]
    intro k
    rw [Submodule.isOrtho_iSup_right]
    intro l
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have h0 : Matrix.toEuclideanLin (N l) (Matrix.toEuclideanLin (N k) a) = 0 := by
      simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [show N l * N k = 0 from hNN l k]
      simp
    rw [h0, inner_zero_left]
  set PV := projMat V with hPV
  set PW := projMat W with hPW
  have hVN : ∀ k, PV * N k = N k := fun k => projMat_mul_self_of_mem V (N k) (hcolV k)
  have hNW : ∀ k, N k * PW = N k := by
    intro k
    have h := projMat_mul_self_of_mem W (N k)ᴴ (hcolW k)
    have h2 := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, projMat_herm, Matrix.conjTranspose_conjTranspose] at h2
  have hVW0 : PV * PW = 0 := projMat_mul_of_orth V W hVW
  have hWV0 : PW * PV = 0 := by
    have h2 := congrArg Matrix.conjTranspose hVW0
    rwa [Matrix.conjTranspose_mul, projMat_herm, projMat_herm, Matrix.conjTranspose_zero] at h2
  -- the operators on the bipartite space
  set L : Matrix (d × d) (d × d) ℂ := Λ ⊗ₖ (1 : Matrix d d ℂ) with hLdef
  have hLh : Lᴴ = L := by
    rw [hLdef, Matrix.conjTranspose_kronecker, hΛh, Matrix.conjTranspose_one]
  set Q := L * P * L with hQdef
  set Pp : Matrix (d × d) (d × d) ℂ := PV ⊗ₖ conjM PW with hPpdef
  have hPph : Ppᴴ = Pp := by
    rw [hPpdef, Matrix.conjTranspose_kronecker, projMat_herm, conjM_herm _ (projMat_herm W)]
  have hLv : ∀ X : Matrix d d ℂ, L *ᵥ vecM X = vecM (Λ * X) := by
    intro X
    have := kron_mulVec_vec Λ (1 : Matrix d d ℂ) X
    rw [conjM_one, Matrix.conjTranspose_one, Matrix.mul_one] at this
    exact this
  have hQ : Q = ∑ k, ketBra (vecM (N k)) := by
    rw [hQdef, hdec, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ketBra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    have h1 : star (vecM (M k)) ᵥ* L = star (L *ᵥ vecM (M k)) := by
      rw [Matrix.star_mulVec, hLh]
    rw [h1, hLv]
  have hPpv : ∀ k, Pp *ᵥ vecM (N k) = vecM (N k) := by
    intro k
    rw [hPpdef, kron_mulVec_vec, projMat_herm, hVN, hNW]
  have hPpQ : Pp * Q = Q := by
    rw [hQ, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ketBra, Matrix.mul_vecMulVec, hPpv]
  have hQPp : Q * Pp = Q := by
    rw [hQ, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ketBra, Matrix.vecMulVec_mul]
    have h1 : star (vecM (N k)) ᵥ* Pp = star (vecM (N k)) := by
      rw [← hPph, ← Matrix.star_mulVec, hPpv]
    rw [h1]
  have hPQP : Pp * Q * Pp = Q := by rw [hPpQ, hQPp]
  -- the mass as a trace against `Q`
  set Y : Matrix (d × d) (d × d) ℂ := (1 : Matrix d d ℂ) ⊗ₖ (conjM Λ * conjM Λ) with hYdef
  have hmass : mass Λ P = (Q * Y).trace.re := by
    rw [mass]
    have h1 : (Λ * Λ) ⊗ₖ (conjM Λ * conjM Λ) = L * Y * L := by
      rw [hLdef, hYdef, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp
    rw [h1]
    congr 1
    rw [hQdef, show P * (L * Y * L) = (P * (L * Y)) * L by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  set Y1 : Matrix (d × d) (d × d) ℂ := PV ⊗ₖ conjM (PW * (Λ * Λ) * PW) with hY1def
  have hY1 : Pp * Y * Pp = Y1 := by
    rw [hPpdef, hYdef, hY1def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, projMat_idem, conjM_mul, conjM_mul, conjM_mul]
  have htr1 : (Q * Y).trace = (Q * Y1).trace := by
    rw [← hY1]
    conv_lhs => rw [← hPQP]
    rw [show Pp * Q * Pp * Y = Pp * (Q * Pp * Y) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  set X1 : Matrix (d × d) (d × d) ℂ := (PV * (Λ * Λ) * PV) ⊗ₖ conjM PW with hX1def
  have hX1 : Pp * (L * L) * Pp = X1 := by
    rw [hPpdef, hLdef, hX1def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, ← conjM_mul, projMat_idem]
  have hdiff : X1 - Q = Pp * (L * (1 - P) * L) * Pp := by
    rw [← hX1]
    conv_lhs => rw [← hPQP]
    rw [hQdef]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hdiffpsd : (X1 - Q).PosSemidef := by
    rw [hdiff]
    have h1 : (L * (1 - P) * L).PosSemidef := by
      have := hPI.mul_mul_conjTranspose_same L
      rwa [hLh] at this
    have := h1.mul_mul_conjTranspose_same Pp
    rwa [hPph] at this
  have hY1psd : Y1.PosSemidef := by
    have h1 : (PW * (Λ * Λ) * PW).PosSemidef := by
      have h2 : PW * (Λ * Λ) * PW = (Λ * PW)ᴴ * (Λ * PW) := by
        rw [Matrix.conjTranspose_mul, projMat_herm, hΛh]
        simp only [Matrix.mul_assoc]
        rfl
      rw [h2]
      exact posSemidef_conjTranspose_mul_self _
    exact (projMat_psd V).kronecker (conjM_psd _ h1)
  have hineq : (Q * Y1).trace.re ≤ (X1 * Y1).trace.re := by
    have := trace_mul_psd (X1 - Q) Y1 hdiffpsd hY1psd
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this
    linarith
  have hX1Y1 : (X1 * Y1).trace = (PV * (Λ * Λ)).trace * star ((PW * (Λ * Λ)).trace) := by
    rw [hX1def, hY1def, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← conjM_mul,
      trace_conjM]
    congr 1
    · rw [Matrix.mul_assoc (PV * (Λ * Λ)) PV PV, projMat_idem, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, projMat_idem]
    · congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projMat_idem, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, projMat_idem]
  have htrpos : ∀ U : Submodule ℂ (EuclideanSpace ℂ d), 0 ≤ (projMat U * (Λ * Λ)).trace := by
    intro U
    have h1 : (projMat U * (Λ * Λ)).trace = ((Λ * projMat U)ᴴ * (Λ * projMat U)).trace := by
      rw [Matrix.conjTranspose_mul, projMat_herm, hΛh,
        show projMat U * Λ * (Λ * projMat U) = (projMat U * (Λ * Λ)) * projMat U by
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (projMat U * (Λ * Λ)) (projMat U),
        ← Matrix.mul_assoc (projMat U) (projMat U), projMat_idem]
    rw [h1]
    exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have ha := htrpos V
  have hb := htrpos W
  have hab : (PV * (Λ * Λ)).trace.re + (PW * (Λ * Λ)).trace.re ≤ 1 := by
    have hR : (1 - PV - PW).PosSemidef := by
      have hPVi : PV * PV = PV := projMat_idem V
      have hPWi : PW * PW = PW := projMat_idem W
      have hidem : (1 - PV - PW) * (1 - PV - PW) = 1 - PV - PW := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPVi, hPWi,
          hVW0, hWV0]
        abel
      have hherm : (1 - PV - PW)ᴴ = 1 - PV - PW := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          projMat_herm, projMat_herm]
      have h3 : 1 - PV - PW = (1 - PV - PW)ᴴ * (1 - PV - PW) := by rw [hherm, hidem]
      rw [h3]
      exact posSemidef_conjTranspose_mul_self _
    have hΛΛ : (Λ * Λ).PosSemidef := by
      rw [show Λ * Λ = Λᴴ * Λ by rw [hΛh]]
      exact posSemidef_conjTranspose_mul_self _
    have := trace_mul_psd _ _ hR hΛΛ
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, trace_self_mul Λ hΛh, hΛF] at this
    linarith
  have ha' := Complex.nonneg_iff.mp ha
  have hb' := Complex.nonneg_iff.mp hb
  have hfin : (X1 * Y1).trace.re = (PV * (Λ * Λ)).trace.re * (PW * (Λ * Λ)).trace.re := by
    rw [hX1Y1, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← ha'.2, ← hb'.2]
    ring
  have hPVi : PV * PV = PV := projMat_idem V
  have hPWi : PW * PW = PW := projMat_idem W
  have hPVh : PVᴴ = PV := projMat_herm V
  have hPWh : PWᴴ = PW := projMat_herm W
  -- the chain of inequalities is tight
  have hQY : (Q * Y1).trace.re = 1 / 4 := by rw [← htr1, ← hmass, hm]
  have ha0 := ha'.1
  have hb0 := hb'.1
  have hab' : 1 / 4 ≤ (PV * (Λ * Λ)).trace.re * (PW * (Λ * Λ)).trace.re := by
    rw [← hfin]; linarith [hineq, hQY]
  have hsum : (PV * (Λ * Λ)).trace.re + (PW * (Λ * Λ)).trace.re = 1 := by
    nlinarith [sq_nonneg ((PV * (Λ * Λ)).trace.re - (PW * (Λ * Λ)).trace.re)]
  have haeq : (PV * (Λ * Λ)).trace.re = 1 / 2 := by
    nlinarith [sq_nonneg ((PV * (Λ * Λ)).trace.re - (PW * (Λ * Λ)).trace.re)]
  have hbeq : (PW * (Λ * Λ)).trace.re = 1 / 2 := by linarith
  have hXQ : (X1 * Y1).trace.re = (Q * Y1).trace.re := by
    rw [hfin, hQY, haeq, hbeq]; norm_num
  -- `Π_V + Π_W = 1`
  set R := 1 - PV - PW with hRdef
  have hRh : Rᴴ = R := by
    rw [hRdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hPVh, hPWh]
  have hRi : R * R = R := by
    simp only [hRdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPVi, hPWi,
      hVW0, hWV0]
    abel
  have hRtr : (R * (Λ * Λ)).trace.re = 0 := by
    rw [hRdef, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, trace_self_mul Λ hΛh, hΛF]
    linarith
  have hΛR : Λ * R = 0 := by
    apply ctm_tr_eq_zero
    have h1 : (Λ * R)ᴴ * (Λ * R) = R * (Λ * Λ) * R := by
      rw [Matrix.conjTranspose_mul, hRh, hΛh]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRi]
    exact hRtr
  have hR0 : R = 0 := by
    calc R = Λ⁻¹ * (Λ * R) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = 0 := by rw [hΛR, Matrix.mul_zero]
  have hPW1 : PW = 1 - PV := by
    have := sub_eq_zero.mp (show (1 - PV) - PW = 0 from hR0)
    exact this.symm
  have hPWorth : PW = projMat Vᗮ := by rw [projMat_orth, hPW1]
  -- `X1 = Q`
  have hzeroXQ : (X1 - Q) * Y1 = 0 := by
    apply psd_mul_eq_zero _ _ hdiffpsd hY1psd
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith
  set G := PW * (Λ * Λ) * PW + PV with hGdef
  have hGinj : ∀ v : d → ℂ, G *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h1 : PV *ᵥ v = 0 := by
      have : PV *ᵥ (G *ᵥ v) = PV *ᵥ v := by
        rw [Matrix.mulVec_mulVec, hGdef, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hVW0, Matrix.zero_mul, Matrix.zero_mul, zero_add, hPVi]
      rw [← this, hv, Matrix.mulVec_zero]
    have h2 : PW *ᵥ v = 0 := by
      have h3 : PW *ᵥ (G *ᵥ v) = (PW * (Λ * Λ) * PW) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, hGdef, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hPWi, hWV0, add_zero]
      rw [hv, Matrix.mulVec_zero] at h3
      have hfac : PW * (Λ * Λ) * PW = (Λ * PW)ᴴ * (Λ * PW) := by
        rw [Matrix.conjTranspose_mul, hPWh, hΛh]
        simp only [Matrix.mul_assoc]
      have h5 : star ((Λ * PW) *ᵥ v) ⬝ᵥ ((Λ * PW) *ᵥ v) = 0 := by
        rw [← dot_conj, ← hfac, ← h3, dotProduct_zero]
      have h6 : Λ *ᵥ (PW *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec]
        exact dotProduct_star_self_eq_zero.mp h5
      calc PW *ᵥ v = Λ⁻¹ *ᵥ (Λ *ᵥ (PW *ᵥ v)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = 0 := by rw [h6, Matrix.mulVec_zero]
    calc v = (PV + PW) *ᵥ v := by rw [hPW1, add_sub_cancel, Matrix.one_mulVec]
      _ = 0 := by rw [Matrix.add_mulVec, h1, h2, add_zero]
  have hGdet : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hGinj v hv)
  have hGPW : G * PW = PW * (Λ * Λ) * PW := by
    rw [hGdef, Matrix.add_mul, Matrix.mul_assoc (PW * (Λ * Λ)) PW PW, hPWi, hVW0, add_zero]
  have hPWG : PW * G = PW * (Λ * Λ) * PW := by
    rw [hGdef, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPWi, hWV0, add_zero]
  have hBinv : PW * (Λ * Λ) * PW * G⁻¹ = PW := by
    rw [← hPWG, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGdet, Matrix.mul_one]
  have hYinv : Y1 * (PV ⊗ₖ conjM G⁻¹) = Pp := by
    rw [hY1def, ← Matrix.mul_kronecker_mul, hPVi, ← conjM_mul, hBinv, hPpdef]
  have hX1Pp : X1 * Pp = X1 := by
    rw [hX1def, hPpdef, ← Matrix.mul_kronecker_mul, ← conjM_mul, hPWi, Matrix.mul_assoc,
      hPVi]
  have hX1Q : X1 = Q := by
    have h1 : X1 - Q = (X1 - Q) * Pp := by rw [Matrix.sub_mul, hX1Pp, hQPp]
    have h2 : X1 - Q = 0 := by
      rw [h1, ← hYinv, ← Matrix.mul_assoc, hzeroXQ, Matrix.zero_mul]
    exact sub_eq_zero.mp h2
  -- the form of `P`
  set Li : Matrix (d × d) (d × d) ℂ := Λ⁻¹ ⊗ₖ (1 : Matrix d d ℂ) with hLidef
  have hLiL : Li * L = 1 := by
    rw [hLidef, hLdef, ← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hLLi : L * Li = 1 := by
    rw [hLidef, hLdef, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hPform : P = (Λ⁻¹ * (PV * (Λ * Λ) * PV) * Λ⁻¹) ⊗ₖ conjM PW := by
    calc P = Li * (L * P * L) * Li := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLiL, Matrix.one_mul, Matrix.mul_assoc,
            hLLi, Matrix.mul_one]
      _ = Li * X1 * Li := by rw [← hQdef, hX1Q]
      _ = (Λ⁻¹ * (PV * (Λ * Λ) * PV) * Λ⁻¹) ⊗ₖ conjM PW := by
          rw [hLidef, hX1def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one]
  set E' := Λ * PV * Λ⁻¹ with hE'def
  have hΛih : (Λ⁻¹)ᴴ = Λ⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hΛh]
  have hE'h : E'ᴴ = Λ⁻¹ * PV * Λ := by
    rw [hE'def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hΛih, hPVh, hΛh,
      Matrix.mul_assoc]
  have hCC : Λ⁻¹ * (PV * (Λ * Λ) * PV) * Λ⁻¹ = E'ᴴ * E' := by
    rw [hE'h, hE'def]
    simp only [Matrix.mul_assoc]
  have hE'E' : E' * E' = E' := by
    rw [hE'def]
    calc Λ * PV * Λ⁻¹ * (Λ * PV * Λ⁻¹) = Λ * PV * (Λ⁻¹ * Λ) * PV * Λ⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Λ * PV * Λ⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc Λ PV PV, hPVi]
  -- a nonzero vector of `W`
  obtain ⟨i0, j0, hij⟩ : ∃ i j, PW i j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : PW = 0 := by ext i j; exact hcon i j
    rw [h0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at hbeq
    norm_num at hbeq
  set w : d → ℂ := fun i => PW i j0 with hwdef
  have hPWw : PW *ᵥ w = w := by
    funext i
    have := congrFun (congrFun hPWi i) j0
    rw [Matrix.mul_apply] at this
    simpa [Matrix.mulVec, dotProduct, hwdef] using this
  have hw0 : w ≠ 0 := fun h => hij (by simpa [hwdef] using congrFun h i0)
  have hs : 0 < star w ⬝ᵥ w :=
    lt_of_le_of_ne (dotProduct_star_self_nonneg w)
      (fun h => hw0 (dotProduct_star_self_eq_zero.mp h.symm))
  have hD : (1 - E'ᴴ * E').PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · intro u
      set v : d × d → ℂ := vecM (vecMulVec u (star w)) with hvdef
      have h1 := hPI.dotProduct_mulVec_nonneg v
      have hPv : P *ᵥ v = vecM (vecMulVec ((E'ᴴ * E') *ᵥ u) (star w)) := by
        rw [hPform, hCC, hvdef, kron_mulVec_vec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
          ← Matrix.star_mulVec, hPWw]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hPv, hvdef, dot_vec, dot_vec,
        ← sub_mul, ← dotProduct_sub] at h1
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hs' := Complex.pos_iff.mp hs
      have h2 := Complex.nonneg_iff.mp h1
      rw [Complex.mul_re, Complex.mul_im, ← hs'.2] at h2
      simp only [mul_zero, sub_zero, add_zero] at h2
      rw [Complex.nonneg_iff]
      constructor
      · exact nonneg_of_mul_nonneg_left h2.1 hs'.1
      · have := h2.2
        rw [zero_add] at this
        rcases mul_eq_zero.mp this.symm with h | h
        · exact h.symm
        · exact absurd h (ne_of_gt hs'.1)
  have hE'herm : E'ᴴ = E' := idem_herm E' hE'E' hD
  have hcomm2 : PV * (Λ * Λ) = (Λ * Λ) * PV := by
    have h1 : Λ⁻¹ * PV * Λ = Λ * PV * Λ⁻¹ := by rw [← hE'h, hE'herm]
    calc PV * (Λ * Λ) = Λ * (Λ⁻¹ * PV * Λ) * Λ := by
          simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = Λ * (Λ * PV * Λ⁻¹) * Λ := by rw [h1]
      _ = (Λ * Λ) * PV := by
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hcomm : PV * Λ = Λ * PV := commute_of_sq Λ PV hΛ hcomm2
  have hC : E'ᴴ * E' = PV := by
    have e1 : Λ⁻¹ * PV * Λ = PV := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mul]
    have e2 : Λ * PV * Λ⁻¹ = PV := by
      rw [← hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [hE'h, hE'def, e1, e2, hPVi]
  refine ⟨V, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [projMat_cut, hPform, hCC, hC, ← hPWorth]
  · have h1 : (Λ * Λ * projMat V).trace = (PV * (Λ * Λ)).trace := Matrix.trace_mul_comm _ _
    rw [h1]
    apply Complex.ext
    · rw [haeq]; norm_num
    · rw [← ha'.2]; norm_num
  · have h1 : (Λ * Λ * projMat Vᗮ).trace = (PW * (Λ * Λ)).trace := by
      rw [← hPWorth]; exact Matrix.trace_mul_comm _ _
    rw [h1]
    apply Complex.ext
    · rw [hbeq]; norm_num
    · rw [← hb'.2]; norm_num
  · exact map_eq_of_commute Λ hdet V hcomm
  · apply map_eq_of_commute Λ hdet Vᗮ
    rw [← hPWorth, hPW1, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
