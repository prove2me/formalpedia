-- Prove2me | solution 1 for MeasSmoothPA.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:26.148747+00:00
-- url     : https://prove2.me/submissions/e01b6a63-4146-4d02-bd8e-15534b66b635

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

open MeasSmoothPA

namespace L6

theorem trace_eq_sum_col {ι : Type*} [Fintype ι] [DecidableEq ι] (U M : Matrix ι ι ℂ) (hU : star U * U = 1)
    (hU' : U * star U = 1) :
    M.trace = ∑ i, star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) := by
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Pi.star_apply,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

variable {d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']

/-- the Hilbert–Schmidt adjoint of `Φ` -/
noncomputable def adj (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (Y : Matrix d' d' ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => (Y * Φ (Matrix.single j i 1)).trace

theorem adj_trace (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (Y : Matrix d' d' ℂ) (X : Matrix d d ℂ) :
    (adj Φ Y * X).trace = (Y * Φ X).trace := by
  have e : ∀ i j, Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    intro i j; rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [e, map_sum, map_smul, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, adj, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem adj_add (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (Y1 Y2 : Matrix d' d' ℂ) :
    adj Φ (Y1 + Y2) = adj Φ Y1 + adj Φ Y2 := by
  ext i j; simp [adj, Matrix.add_mul, Matrix.trace_add]

theorem adj_smul (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (c : ℂ) (Y : Matrix d' d' ℂ) :
    adj Φ (c • Y) = c • adj Φ Y := by
  ext i j; simp [adj, Matrix.smul_mul, Matrix.trace_smul]

/-- the Hermitian part of the adjoint -/
noncomputable def H (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (Y : Matrix d' d' ℂ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (adj Φ Y + (adj Φ Y)ᴴ)

theorem H_herm (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (Y : Matrix d' d' ℂ) : (H Φ Y)ᴴ = H Φ Y := by
  unfold H
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  have : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.star_def, Complex.conj_ofReal]
  rw [this, add_comm]

theorem H_add (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (Y1 Y2 : Matrix d' d' ℂ) :
    H Φ (Y1 + Y2) = H Φ Y1 + H Φ Y2 := by
  unfold H
  rw [adj_add, Matrix.conjTranspose_add, ← smul_add]
  congr 1
  abel

theorem H_rsmul (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (c : ℝ) (Y : Matrix d' d' ℂ) :
    H Φ ((c : ℂ) • Y) = (c : ℂ) • H Φ Y := by
  unfold H
  rw [adj_smul, Matrix.conjTranspose_smul]
  have : star (c : ℂ) = c := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [this, ← smul_add, smul_comm]

theorem H_sum (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) {κ : Type*} (s : Finset κ)
    (Y : κ → Matrix d' d' ℂ) : H Φ (∑ k ∈ s, Y k) = ∑ k ∈ s, H Φ (Y k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold H
    simp only [Finset.sum_empty]
    have : adj Φ (0 : Matrix d' d' ℂ) = 0 := by ext i j; simp [adj]
    rw [this]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, H_add, ih]

theorem quad_eq_trace {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (v : κ → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = (M * Matrix.vecMulVec v (star v)).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem herm_quad_real {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (hM : Mᴴ = M) (v : κ → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = (((star v ⬝ᵥ (M *ᵥ v)).re : ℝ) : ℂ) := by
  have h : starRingEnd ℂ (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    have e1 : starRingEnd ℂ (star v ⬝ᵥ (M *ᵥ v)) = star (M *ᵥ v) ⬝ᵥ v := by
      rw [← Complex.star_def, Matrix.star_dotProduct, star_star]
    rw [e1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM]
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem trace_herm_re {κ : Type*} [Fintype κ] (M X : Matrix κ κ ℂ) (hX : Xᴴ = X) :
    (Mᴴ * X).trace.re = (M * X).trace.re := by
  have : (Mᴴ * X).trace = starRingEnd ℂ (X * M).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX]
  rw [this, Complex.conj_re, Matrix.trace_mul_comm]

theorem H_re_trace (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (Y : Matrix d' d' ℂ) (X : Matrix d d ℂ)
    (hX : Xᴴ = X) : (H Φ Y * X).trace.re = (Y * Φ X).trace.re := by
  have e : (H Φ Y * X).trace = (1 / 2 : ℂ) * ((adj Φ Y * X).trace + ((adj Φ Y)ᴴ * X).trace) := by
    unfold H
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, smul_eq_mul]
  rw [e]
  have h1 := trace_herm_re (adj Φ Y) X hX
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.add_re, h1,
    ← adj_trace Φ Y X]
  ring

theorem trace_psd_mul_nonneg (Y P : Matrix d d ℂ) (hY : Y.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Y * P).trace.re := by
  set hPh := hP.1
  set U := (hPh.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (Y * P) hUU hUU', Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hc : (fun k => U k i) = ⇑(hPh.eigenvectorBasis i) := by funext k; simp [U]
  rw [← Matrix.mulVec_mulVec, hc, hPh.mulVec_eigenvectorBasis, Matrix.mulVec_smul, dotProduct_smul]
  rw [← hc]
  have h1 := hY.dotProduct_mulVec_nonneg (fun k => U k i)
  have h2 := hP.eigenvalues_nonneg i
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_nonneg h2 (Complex.nonneg_iff.mp h1).1

theorem H_psd (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hpos : IsPositiveMap Φ) (Y : Matrix d' d' ℂ)
    (hY : Y.PosSemidef) : (H Φ Y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (H_herm Φ Y) (fun v => ?_)
  rw [herm_quad_real _ (H_herm Φ Y), quad_eq_trace,
    H_re_trace Φ Y _ (by rw [Matrix.conjTranspose_vecMulVec, star_star])]
  have hP : (Φ (Matrix.vecMulVec v (star v))).PosSemidef := hpos _ (Matrix.posSemidef_vecMulVec_self_star v)
  exact_mod_cast trace_psd_mul_nonneg Y _ hY hP

theorem H_one_le (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (htr : IsTraceNonincreasing Φ) :
    (1 - H Φ 1).PosSemidef := by
  have hh : (1 - H Φ 1)ᴴ = 1 - H Φ 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, H_herm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh (fun v => ?_)
  rw [herm_quad_real _ hh, quad_eq_trace, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    Matrix.one_mul, H_re_trace Φ 1 _ (by rw [Matrix.conjTranspose_vecMulVec, star_star]), Matrix.one_mul]
  have h := htr _ (Matrix.posSemidef_vecMulVec_self_star v)
  have : (0 : ℝ) ≤ (Matrix.vecMulVec v (star v)).trace.re - (Φ (Matrix.vecMulVec v (star v))).trace.re := by
    linarith
  exact_mod_cast this

/-- Euclidean norm of a vector -/
noncomputable def vn {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ := ‖(EuclideanSpace.equiv κ ℂ).symm v‖

theorem vn_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vn v := norm_nonneg _

theorem dot_self {κ : Type*} [Fintype κ] (v : κ → ℂ) : star v ⬝ᵥ v = ((vn v ^ 2 : ℝ) : ℂ) := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.conj_mul']

theorem norm_dot_le {κ : Type*} [Fintype κ] (u v : κ → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vn u * vn v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) ((EuclideanSpace.equiv κ ℂ).symm u)
    ((EuclideanSpace.equiv κ ℂ).symm v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  have e : ((EuclideanSpace.equiv κ ℂ).symm v).ofLp ⬝ᵥ star ((EuclideanSpace.equiv κ ℂ).symm u).ofLp =
      star u ⬝ᵥ v := by
    rw [dotProduct_comm]; rfl
  rw [e] at h
  exact h

/-- matrix square root -/
noncomputable def rt (A : Matrix d d ℂ) : Matrix d d ℂ := cfc Real.sqrt A

theorem rt_herm (A : Matrix d d ℂ) : (rt A)ᴴ = rt A := by
  have : IsSelfAdjoint (cfc Real.sqrt A) := cfc_predicate _ _
  exact this

theorem rt_mul_self (A : Matrix d d ℂ) (hA : A.PosSemidef) : rt A * rt A = A := by
  unfold rt
  have hsa : IsSelfAdjoint A := hA.isHermitian
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  conv_rhs => rw [← cfc_id' ℝ A]
  apply cfc_congr
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]

/-- Cauchy–Schwarz for a positive semidefinite form -/
theorem cs_psd (X : Matrix d d ℂ) (hX : X.PosSemidef) (a b : d → ℂ) :
    ‖star a ⬝ᵥ (X *ᵥ b)‖ ≤ Real.sqrt (star a ⬝ᵥ (X *ᵥ a)).re * Real.sqrt (star b ⬝ᵥ (X *ᵥ b)).re := by
  set R := rt X
  have hR : Rᴴ = R := rt_herm X
  have hRR : R * R = X := rt_mul_self X hX
  have key : ∀ x y : d → ℂ, star x ⬝ᵥ (X *ᵥ y) = star (R *ᵥ x) ⬝ᵥ (R *ᵥ y) := by
    intro x y
    rw [← hRR, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hR]
  have hsq : ∀ x : d → ℂ, Real.sqrt (star x ⬝ᵥ (X *ᵥ x)).re = vn (R *ᵥ x) := by
    intro x
    rw [key, dot_self, Complex.ofReal_re, Real.sqrt_sq (vn_nonneg _)]
  rw [hsq, hsq, key]
  exact norm_dot_le _ _

theorem conj_diag_eq_sum (U : Matrix d d ℂ) (f : d → ℂ) :
    U * Matrix.diagonal f * star U = ∑ k, f k • Matrix.vecMulVec (fun i => U i k) (star fun i => U i k) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.star_apply, Pi.star_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

theorem herm_decomp (A : Matrix d d ℂ) (hA : A.IsHermitian) :
    A = ∑ k, ((hA.eigenvalues k : ℝ) : ℂ) • Matrix.vecMulVec (fun i => (hA.eigenvectorUnitary : Matrix d d ℂ) i k)
        (star fun i => (hA.eigenvectorUnitary : Matrix d d ℂ) i k) ∧
    A * A = ∑ k, ((hA.eigenvalues k ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (fun i => (hA.eigenvectorUnitary : Matrix d d ℂ) i k)
        (star fun i => (hA.eigenvectorUnitary : Matrix d d ℂ) i k) ∧
    (1 : Matrix d d ℂ) = ∑ k, ((1 : ℝ) : ℂ) • Matrix.vecMulVec (fun i => (hA.eigenvectorUnitary : Matrix d d ℂ) i k)
        (star fun i => (hA.eigenvectorUnitary : Matrix d d ℂ) i k) := by
  set U := (hA.eigenvectorUnitary : Matrix d d ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : A = U * Matrix.diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← conj_diag_eq_sum]; exact hspec
  · rw [← conj_diag_eq_sum]
    conv_lhs => rw [hspec]
    rw [show U * Matrix.diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) * star U *
        (U * Matrix.diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) * star U) =
        U * (Matrix.diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) * (star U * U) *
          Matrix.diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ))) * star U by
        simp only [Matrix.mul_assoc]]
    rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 2
    funext k; push_cast; ring
  · rw [← conj_diag_eq_sum]
    have : Matrix.diagonal (fun _ : d => ((1 : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; simp
    rw [this, Matrix.mul_one, hUU']

theorem quad_sum_smul {κ ν : Type*} [Fintype κ] [Fintype ν] (c : ν → ℝ) (X : ν → Matrix κ κ ℂ)
    (a b : κ → ℂ) :
    (star a ⬝ᵥ ((∑ k, ((c k : ℝ) : ℂ) • X k) *ᵥ b)).re = ∑ k, c k * (star a ⬝ᵥ (X k *ᵥ b)).re := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem kadison_vec (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hpos : IsPositiveMap Φ)
    (htr : IsTraceNonincreasing Φ) (A : Matrix d' d' ℂ) (hA : A.IsHermitian) (v : d → ℂ) :
    (star (H Φ A *ᵥ v) ⬝ᵥ (H Φ A *ᵥ v)).re ≤ (star v ⬝ᵥ (H Φ (A * A) *ᵥ v)).re := by
  obtain ⟨hdA, hdA2, hd1⟩ := herm_decomp A hA
  set U := (hA.eigenvectorUnitary : Matrix d' d' ℂ)
  set lam := hA.eigenvalues
  set P : d' → Matrix d' d' ℂ := fun k => Matrix.vecMulVec (fun i => U i k) (star fun i => U i k)
  set X : d' → Matrix d d ℂ := fun k => H Φ (P k) with hXdef
  have hXpsd : ∀ k, (X k).PosSemidef := fun k =>
    H_psd Φ hpos (P k) (Matrix.posSemidef_vecMulVec_self_star _)
  have hY : H Φ A = ∑ k, ((lam k : ℝ) : ℂ) • X k := by
    conv_lhs => rw [hdA]
    rw [H_sum]
    exact Finset.sum_congr rfl (fun k _ => H_rsmul Φ _ _)
  have hY2 : H Φ (A * A) = ∑ k, ((lam k ^ 2 : ℝ) : ℂ) • X k := by
    rw [hdA2, H_sum]
    exact Finset.sum_congr rfl (fun k _ => H_rsmul Φ _ _)
  have h1 : H Φ 1 = ∑ k, ((1 : ℝ) : ℂ) • X k := by
    rw [hd1, H_sum]
    exact Finset.sum_congr rfl (fun k _ => H_rsmul Φ _ _)
  set w := H Φ A *ᵥ v with hw
  set q : d' → (d → ℂ) → ℝ := fun k x => (star x ⬝ᵥ (X k *ᵥ x)).re with hq
  have hq0 : ∀ k x, 0 ≤ q k x := fun k x => (Complex.nonneg_iff.mp ((hXpsd k).dotProduct_mulVec_nonneg x)).1
  have hL : (star w ⬝ᵥ w).re = ∑ k, lam k * (star w ⬝ᵥ (X k *ᵥ v)).re := by
    calc (star w ⬝ᵥ w).re = (star w ⬝ᵥ (H Φ A *ᵥ v)).re := rfl
      _ = (star w ⬝ᵥ ((∑ k, ((lam k : ℝ) : ℂ) • X k) *ᵥ v)).re := by rw [hY]
      _ = ∑ k, lam k * (star w ⬝ᵥ (X k *ᵥ v)).re := quad_sum_smul _ _ _ _
  have hterm : ∀ k, lam k * (star w ⬝ᵥ (X k *ᵥ v)).re ≤ Real.sqrt (q k w) * (|lam k| * Real.sqrt (q k v)) := by
    intro k
    calc lam k * (star w ⬝ᵥ (X k *ᵥ v)).re ≤ |lam k| * ‖star w ⬝ᵥ (X k *ᵥ v)‖ := by
          calc lam k * (star w ⬝ᵥ (X k *ᵥ v)).re ≤ |lam k * (star w ⬝ᵥ (X k *ᵥ v)).re| := le_abs_self _
            _ = |lam k| * |(star w ⬝ᵥ (X k *ᵥ v)).re| := abs_mul _ _
            _ ≤ |lam k| * ‖star w ⬝ᵥ (X k *ᵥ v)‖ :=
                mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
      _ ≤ |lam k| * (Real.sqrt (q k w) * Real.sqrt (q k v)) :=
          mul_le_mul_of_nonneg_left (cs_psd (X k) (hXpsd k) w v) (abs_nonneg _)
      _ = Real.sqrt (q k w) * (|lam k| * Real.sqrt (q k v)) := by ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => Real.sqrt (q k w))
    (fun k => |lam k| * Real.sqrt (q k v))
  have hf2 : ∑ k, Real.sqrt (q k w) ^ 2 = (star w ⬝ᵥ (H Φ 1 *ᵥ w)).re := by
    rw [h1, quad_sum_smul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.sq_sqrt (hq0 k w), one_mul]
  have hg2 : ∑ k, (|lam k| * Real.sqrt (q k v)) ^ 2 = (star v ⬝ᵥ (H Φ (A * A) *ᵥ v)).re := by
    rw [hY2, quad_sum_smul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_pow, sq_abs, Real.sq_sqrt (hq0 k v)]
  have hone : (star w ⬝ᵥ (H Φ 1 *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
    have := (Complex.nonneg_iff.mp ((H_one_le Φ htr).dotProduct_mulVec_nonneg w)).1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at this
    linarith
  set Lw := (star w ⬝ᵥ w).re with hLw
  set R := (star v ⬝ᵥ (H Φ (A * A) *ᵥ v)).re with hR
  have hLw0 : 0 ≤ Lw := by
    rw [hLw, dot_self, Complex.ofReal_re]; positivity
  have hR0 : 0 ≤ R := by
    have hAA : (A * A).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self A
      rwa [hA.eq] at this
    exact (Complex.nonneg_iff.mp ((H_psd Φ hpos _ hAA).dotProduct_mulVec_nonneg v)).1
  have hmain : Lw ≤ Real.sqrt Lw * Real.sqrt R := by
    calc Lw = ∑ k, lam k * (star w ⬝ᵥ (X k *ᵥ v)).re := hL
      _ ≤ ∑ k, Real.sqrt (q k w) * (|lam k| * Real.sqrt (q k v)) := Finset.sum_le_sum (fun k _ => hterm k)
      _ ≤ Real.sqrt (∑ k, Real.sqrt (q k w) ^ 2) * Real.sqrt (∑ k, (|lam k| * Real.sqrt (q k v)) ^ 2) := hCS
      _ = Real.sqrt (star w ⬝ᵥ (H Φ 1 *ᵥ w)).re * Real.sqrt R := by rw [hf2, hg2]
      _ ≤ Real.sqrt Lw * Real.sqrt R := by
          gcongr
  rcases eq_or_lt_of_le hLw0 with h | h
  · rw [← h]; exact hR0
  · have hs : 0 < Real.sqrt Lw := Real.sqrt_pos.mpr h
    have h2 : Real.sqrt Lw ≤ Real.sqrt R := by
      have : Real.sqrt Lw * Real.sqrt Lw ≤ Real.sqrt Lw * Real.sqrt R := by
        rw [Real.mul_self_sqrt hLw0]; exact hmain
      exact le_of_mul_le_mul_left this hs
    exact (Real.sqrt_le_sqrt_iff hR0).mp h2

theorem trace_mul_psd (M σ : Matrix d d ℂ) (hσ : σ.PosSemidef) :
    (M * σ).trace.re = ∑ i, hσ.1.eigenvalues i *
      (star (fun k => (hσ.1.eigenvectorUnitary : Matrix d d ℂ) k i) ⬝ᵥ
        (M *ᵥ fun k => (hσ.1.eigenvectorUnitary : Matrix d d ℂ) k i)).re := by
  set hσh := hσ.1
  set U := (hσh.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (M * σ) hUU hUU', Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : (fun k => U k i) = ⇑(hσh.eigenvectorBasis i) := by funext k; simp [U]
  rw [← Matrix.mulVec_mulVec, hc, hσh.mulVec_eigenvectorBasis, Matrix.mulVec_smul, dotProduct_smul,
    ← hc, Complex.real_smul, Complex.re_ofReal_mul]

theorem kadison_trace (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hpos : IsPositiveMap Φ)
    (htr : IsTraceNonincreasing Φ) (A : Matrix d' d' ℂ) (hA : A.IsHermitian) (σ : Matrix d d ℂ)
    (hσ : σ.PosSemidef) : (H Φ A * H Φ A * σ).trace.re ≤ (H Φ (A * A) * σ).trace.re := by
  rw [trace_mul_psd _ σ hσ, trace_mul_psd _ σ hσ]
  refine Finset.sum_le_sum (fun i _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (hσ.eigenvalues_nonneg i)
  set c := fun k => (hσ.1.eigenvectorUnitary : Matrix d d ℂ) k i
  have e : star c ⬝ᵥ ((H Φ A * H Φ A) *ᵥ c) = star (H Φ A *ᵥ c) ⬝ᵥ (H Φ A *ᵥ c) := by
    rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, H_herm]
  rw [e]
  exact kadison_vec Φ hpos htr A hA c

end L6

/-- **Lemma 6** (Data processing; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 6, p. 17). For any
positive and trace-non-increasing linear map `ℰ` (between operator spaces of possibly different
finite dimensions), any quantum state `ρ`, any `σ ≥ 0` and any `ε ∈ [0, 1)`:
`Dual(ℰ(ρ), ℰ(σ), ε) ≤ Dual(ρ, σ, ε)`. -/
theorem solution {d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hpos : IsPositiveMap Φ)
    (htr : IsTraceNonincreasing Φ) (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    dual (Φ ρ) (Φ σ) ε ≤ dual ρ σ ε
:= by
  unfold dual
  refine iSup₂_le (fun W' hW' => ?_)
  have hW'h : W'ᴴ = W' := hW'.1.1
  have hρh : ρᴴ = ρ := hρ.1.1
  have hσh : σᴴ = σ := hσ.1
  set W := L6.H Φ W' with hWdef
  have hfeas : W.PosSemidef ∧ (1 - W).PosSemidef := by
    refine ⟨L6.H_psd Φ hpos W' hW'.1, ?_⟩
    have hsplit : 1 - W = (1 - L6.H Φ 1) + L6.H Φ (1 - W') := by
      have := L6.H_add Φ (1 - W') W'
      rw [sub_add_cancel] at this
      rw [hWdef, this]
      abel
    rw [hsplit]
    exact (L6.H_one_le Φ htr).add (L6.H_psd Φ hpos _ hW'.2)
  refine le_trans ?_ (le_iSup₂_of_le W hfeas le_rfl)
  have hnum : (W * ρ).trace.re = (W' * Φ ρ).trace.re := L6.H_re_trace Φ W' ρ hρh
  have hden : (W * W * σ).trace.re ≤ (W' * W' * Φ σ).trace.re := by
    have h1 := L6.kadison_trace Φ hpos htr W' hW'.1.1 σ hσ
    rw [L6.H_re_trace Φ (W' * W') σ hσh] at h1
    exact h1
  rw [hnum]
  exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hden) _
