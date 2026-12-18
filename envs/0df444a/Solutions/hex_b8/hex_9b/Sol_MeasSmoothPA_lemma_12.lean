-- Prove2me | solution 1 for MeasSmoothPA.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:46:59.077144+00:00
-- url     : https://prove2.me/submissions/0c9da918-cb85-42af-ad11-049aadb3d44e

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

open MeasSmoothPA

namespace TN

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean norm of a vector -/
noncomputable def vn {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ := ‖(EuclideanSpace.equiv κ ℂ).symm v‖

theorem vn_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vn v := norm_nonneg _

theorem vn_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ) (v : μ → ℂ) :
    vn (A *ᵥ v) ≤ ‖A‖ * vn v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv μ ℂ).symm v)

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

/-- trace through the columns of a unitary -/
theorem trace_eq_sum_col (U M : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) :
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

theorem traceNorm_eq (Y : Matrix ι ι ℂ) :
    traceNorm Y = ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i) := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  unfold traceNorm
  rw [hQ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- the column data of `Y†Y` -/
theorem col_facts (Y : Matrix ι ι ℂ) (i : ι) :
    let hQ := Matrix.isHermitian_conjTranspose_mul_self Y
    let c : ι → ℂ := fun k => (hQ.eigenvectorUnitary : Matrix ι ι ℂ) k i
    vn c = 1 ∧ vn (Y *ᵥ c) = Real.sqrt (hQ.eigenvalues i) := by
  intro hQ c
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hc1 : star c ⬝ᵥ c = 1 := by
    have := congrFun (congrFun hUU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [Matrix.star_apply] at this
    simp only [dotProduct, Pi.star_apply, c]
    exact this
  have hvn1 : vn c = 1 := by
    have h := dot_self c
    rw [hc1] at h
    have h2 : vn c ^ 2 = 1 := by exact_mod_cast h.symm
    have h0 := vn_nonneg c
    nlinarith
  refine ⟨hvn1, ?_⟩
  have hceq : c = ⇑(hQ.eigenvectorBasis i) := by
    funext k; simp [c]
  have heig : (Yᴴ * Y) *ᵥ c = (hQ.eigenvalues i : ℂ) • c := by
    rw [hceq, Matrix.IsHermitian.mulVec_eigenvectorBasis]
    rfl
  have hsq : star (Y *ᵥ c) ⬝ᵥ (Y *ᵥ c) = (hQ.eigenvalues i : ℂ) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, heig,
      dotProduct_smul, hc1]
    simp
  have h := dot_self (Y *ᵥ c)
  rw [hsq] at h
  have h2 : vn (Y *ᵥ c) ^ 2 = hQ.eigenvalues i := by exact_mod_cast h.symm
  rw [← h2, Real.sqrt_sq (vn_nonneg _)]

/-- `Re Tr(WY) ≤ ‖W‖ ‖Y‖₁` -/
theorem re_trace_le (W Y : Matrix ι ι ℂ) : (W * Y).trace.re ≤ ‖W‖ * traceNorm Y := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (W * Y) hUU hUU', traceNorm_eq, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨h1, h2⟩ := col_facts Y i
  set c : ι → ℂ := fun k => U k i
  rw [← Matrix.mulVec_mulVec]
  calc (star c ⬝ᵥ (W *ᵥ (Y *ᵥ c))).re ≤ ‖star c ⬝ᵥ (W *ᵥ (Y *ᵥ c))‖ := Complex.re_le_norm _
    _ ≤ vn c * vn (W *ᵥ (Y *ᵥ c)) := norm_dot_le _ _
    _ ≤ 1 * (‖W‖ * vn (Y *ᵥ c)) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left (vn_mulVec W _) zero_le_one
    _ = ‖W‖ * Real.sqrt (hQ.eigenvalues i) := by rw [h2, one_mul]

theorem norm_diag_le (v : ι → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) : ‖(Matrix.diagonal v : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr hv

theorem norm_unitary_le (U : Matrix ι ι ℂ) (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← Matrix.star_eq_conjTranspose, hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diag_le _ (fun i => by simp)
  have h0 := norm_nonneg U
  nlinarith

/-- a contraction attaining the trace norm -/
theorem exists_dual (Y : Matrix ι ι ℂ) :
    ∃ W : Matrix ι ι ℂ, ‖W‖ ≤ 1 ∧ (W * Y).trace.re = traceNorm Y := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set μ := hQ.eigenvalues
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => (Matrix.posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg i
  have hD : star U * (Yᴴ * Y) * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    have := hQ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  set lam : ι → ℝ := fun i => if μ i = 0 then 0 else 1 / Real.sqrt (μ i) with hlam
  set Λ : Matrix ι ι ℂ := Matrix.diagonal (fun i => (lam i : ℂ)) with hΛ
  refine ⟨U * Λ * star U * Yᴴ, ?_, ?_⟩
  · -- norm bound
    have hWW : (U * Λ * star U * Yᴴ) * (U * Λ * star U * Yᴴ)ᴴ =
        U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U := by
      have hΛh : Λᴴ = Λ := by
        rw [hΛ, Matrix.diagonal_conjTranspose]
        congr 1; funext i; simp
      have hsU : (star U)ᴴ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hΛh, hsU, ← Matrix.star_eq_conjTranspose]
      calc U * Λ * star U * Yᴴ * (Y * (U * (Λ * star U)))
          = U * Λ * (star U * (Yᴴ * Y) * U) * Λ * star U := by simp only [Matrix.mul_assoc]
        _ = U * Λ * Matrix.diagonal (fun i => (μ i : ℂ)) * Λ * star U := by rw [hD]
        _ = U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U := by
            rw [hΛ, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc U,
              Matrix.diagonal_mul_diagonal]
            congr 3
            funext i
            push_cast; ring
    have hv : ∀ i, ‖((lam i * μ i * lam i : ℝ) : ℂ)‖ ≤ 1 := by
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [hlam]
      split_ifs with h
      · simp
      · have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm h)
        have hs : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ0 i)
        have hs0 : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr hpos
        have : 1 / Real.sqrt (μ i) * μ i * (1 / Real.sqrt (μ i)) = 1 := by
          field_simp; linarith
        rw [this]; simp
    have hn : ‖(U * Λ * star U * Yᴴ) * (U * Λ * star U * Yᴴ)ᴴ‖ ≤ 1 := by
      rw [hWW]
      have hsU : star (star U) * star U = 1 := by rw [star_star]; exact hUU'
      calc ‖U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U‖
          ≤ ‖U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ))‖ * ‖star U‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ))‖) * ‖star U‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * 1) * 1 := by
            gcongr
            · exact norm_unitary_le U hUU
            · exact norm_diag_le _ hv
            · exact norm_unitary_le (star U) hsU
        _ = 1 := by ring
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (U * Λ * star U * Yᴴ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
    rw [h] at hn
    have h0 := norm_nonneg (U * Λ * star U * Yᴴ)
    nlinarith
  · -- trace identity
    have htr : (U * Λ * star U * Yᴴ * Y).trace = (Λ * (star U * (Yᴴ * Y) * U)).trace := by
      rw [show U * Λ * star U * Yᴴ * Y = U * (Λ * star U * Yᴴ * Y) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      congr 1
      simp only [Matrix.mul_assoc]
    rw [htr, hD, hΛ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
      traceNorm_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    change lam i * μ i = Real.sqrt (μ i)
    simp only [hlam]
    split_ifs with h
    · rw [h, Real.sqrt_zero, zero_mul]
    · have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm h)
      have hs : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ0 i)
      have hs0 : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr hpos
      field_simp
      linarith

theorem traceNorm_nonneg (Y : Matrix ι ι ℂ) : 0 ≤ traceNorm Y := by
  rw [traceNorm_eq]
  exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

theorem traceNorm_le_of (Y : Matrix ι ι ℂ) (c : ℝ)
    (h : ∀ W : Matrix ι ι ℂ, ‖W‖ ≤ 1 → (W * Y).trace.re ≤ c) : traceNorm Y ≤ c := by
  obtain ⟨W, hW, hWY⟩ := exists_dual Y
  rw [← hWY]; exact h W hW

theorem traceNorm_eq_zero {Y : Matrix ι ι ℂ} (h : traceNorm Y = 0) : Y = 0 := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  have hμ0 : ∀ i, 0 ≤ hQ.eigenvalues i := fun i =>
    (Matrix.posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg i
  rw [traceNorm_eq] at h
  have hall : ∀ i, Real.sqrt (hQ.eigenvalues i) = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.sqrt_nonneg (hQ.eigenvalues j))).mp h
    exact this i (Finset.mem_univ i)
  have hz : ∀ i, hQ.eigenvalues i = 0 := by
    intro i
    have := hall i
    rwa [Real.sqrt_eq_zero (hμ0 i)] at this
  have hQ0 : Yᴴ * Y = 0 := by
    rw [hQ.spectral_theorem]
    have : (RCLike.ofReal ∘ hQ.eigenvalues : ι → ℂ) = 0 := by
      funext i; simp [hz i]
    rw [this]
    simp
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hQ0

theorem opNorm_le_of_vn {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (M : Matrix κ μ ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, vn (M *ᵥ y) ≤ c * vn y) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc (fun x => h (WithLp.ofLp x))

theorem vn_sq {κ : Type*} [Fintype κ] (v : κ → ℂ) : vn v ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem star_dot_conjTranspose_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix κ μ ℂ)
    (x : μ → ℂ) (v : κ → ℂ) : star x ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- generalized Kraus duality bound -/
theorem norm_sum_conj_le {κ μ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    [Fintype ν]
    (A B : ν → Matrix κ μ ℂ) (W : Matrix κ κ ℂ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ α ^ 2 * vn x ^ 2)
    (hB : ∀ y, ∑ a, vn (B a *ᵥ y) ^ 2 ≤ β ^ 2 * vn y ^ 2) :
    ‖∑ a, (A a)ᴴ * W * B a‖ ≤ ‖W‖ * α * β := by
  apply opNorm_le_of_vn _ _ (by positivity)
  intro y
  set M := ∑ a, (A a)ᴴ * W * B a
  set z := M *ᵥ y
  have hz_expand : z = ∑ a, (A a)ᴴ *ᵥ (W *ᵥ (B a *ᵥ y)) := by
    simp only [z, M, Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hz : star z ⬝ᵥ z = ∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y)) := by
    calc star z ⬝ᵥ z = star z ⬝ᵥ (∑ a, (A a)ᴴ *ᵥ (W *ᵥ (B a *ᵥ y))) := by rw [← hz_expand]
      _ = ∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y)) := by
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl (fun a _ => star_dot_conjTranspose_mulVec _ _ _)
  have h1 : vn z ^ 2 ≤ ‖W‖ * (Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) * Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2)) := by
    have e := dot_self z
    rw [hz] at e
    have e2 : vn z ^ 2 = (∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re := by
      rw [e, Complex.ofReal_re]
    rw [e2, Complex.re_sum]
    calc ∑ a, (star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re
        ≤ ∑ a, ‖W‖ * (vn (A a *ᵥ z) * vn (B a *ᵥ y)) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          calc (star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re
              ≤ ‖star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))‖ := Complex.re_le_norm _
            _ ≤ vn (A a *ᵥ z) * vn (W *ᵥ (B a *ᵥ y)) := norm_dot_le _ _
            _ ≤ vn (A a *ᵥ z) * (‖W‖ * vn (B a *ᵥ y)) :=
                mul_le_mul_of_nonneg_left (vn_mulVec _ _) (vn_nonneg _)
            _ = ‖W‖ * (vn (A a *ᵥ z) * vn (B a *ᵥ y)) := by ring
      _ = ‖W‖ * ∑ a, vn (A a *ᵥ z) * vn (B a *ᵥ y) := by rw [Finset.mul_sum]
      _ ≤ ‖W‖ * (Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) * Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
  have h2 : Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) ≤ α * vn z := by
    rw [Real.sqrt_le_left (mul_nonneg hα (vn_nonneg z))]
    calc ∑ a, vn (A a *ᵥ z) ^ 2 ≤ α ^ 2 * vn z ^ 2 := hA z
      _ = (α * vn z) ^ 2 := by ring
  have h3 : Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2) ≤ β * vn y := by
    rw [Real.sqrt_le_left (mul_nonneg hβ (vn_nonneg y))]
    calc ∑ a, vn (B a *ᵥ y) ^ 2 ≤ β ^ 2 * vn y ^ 2 := hB y
      _ = (β * vn y) ^ 2 := by ring
  have h4 : vn z ^ 2 ≤ ‖W‖ * ((α * vn z) * (β * vn y)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by have := vn_nonneg z; positivity)
  have hz0 := vn_nonneg z
  have hy0 := vn_nonneg y
  have hW0 := norm_nonneg W
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h]; positivity
  · have : vn z ≤ ‖W‖ * α * β * vn y := by
      have h5 : vn z * vn z ≤ vn z * (‖W‖ * α * β * vn y) := by nlinarith
      exact le_of_mul_le_mul_left h5 h
    exact this

theorem trace_sandwich {κ μ : Type*} [Fintype κ] [Fintype μ] (W : Matrix κ κ ℂ) (C : Matrix κ μ ℂ)
    (Z : Matrix μ μ ℂ) (D : Matrix κ μ ℂ) :
    (W * (C * Z * Dᴴ)).trace = (Dᴴ * W * C * Z).trace := by
  rw [show W * (C * Z * Dᴴ) = (W * C * Z) * Dᴴ by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- contraction of the trace norm under a Kraus-type sum -/
theorem traceNorm_kraus_le {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (A : ν → Matrix κ ι ℂ) (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2) (Z : Matrix ι ι ℂ) :
    traceNorm (∑ a, A a * Z * (A a)ᴴ) ≤ traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * ∑ a, A a * Z * (A a)ᴴ).trace = ((∑ a, (A a)ᴴ * W * A a) * Z).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [trace_sandwich]
  rw [e]
  calc ((∑ a, (A a)ᴴ * W * A a) * Z).trace.re ≤ ‖∑ a, (A a)ᴴ * W * A a‖ * traceNorm Z :=
        re_trace_le _ _
    _ ≤ (‖W‖ * 1 * 1) * traceNorm Z := by
        gcongr
        · exact traceNorm_nonneg Z
        · exact norm_sum_conj_le A A W 1 1 zero_le_one zero_le_one hA hA
    _ ≤ traceNorm Z := by
        have := traceNorm_nonneg Z
        nlinarith

/-- difference of two Kraus-type sums -/
theorem traceNorm_kraus_sub_le {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (C D : ν → Matrix κ ι ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hC : ∀ x, ∑ a, vn (C a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2)
    (hD : ∀ x, ∑ a, vn (D a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2)
    (hΔ : ∀ x, ∑ a, vn ((C a - D a) *ᵥ x) ^ 2 ≤ ε ^ 2 * vn x ^ 2) (Z : Matrix ι ι ℂ) :
    traceNorm (∑ a, C a * Z * (C a)ᴴ - ∑ a, D a * Z * (D a)ᴴ) ≤ 2 * ε * traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * (∑ a, C a * Z * (C a)ᴴ - ∑ a, D a * Z * (D a)ᴴ)).trace =
      ((∑ a, (C a)ᴴ * W * (C a - D a)) * Z).trace + ((∑ a, (C a - D a)ᴴ * W * D a) * Z).trace := by
    rw [← Finset.sum_sub_distrib, Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum,
      Matrix.sum_mul, Matrix.trace_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have : C a * Z * (C a)ᴴ - D a * Z * (D a)ᴴ = (C a - D a) * Z * (C a)ᴴ + D a * Z * (C a - D a)ᴴ := by
      rw [Matrix.conjTranspose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [this, Matrix.mul_add, Matrix.trace_add, trace_sandwich, trace_sandwich]
  rw [e, Complex.add_re]
  have h1 := re_trace_le (∑ a, (C a)ᴴ * W * (C a - D a)) Z
  have h2 := re_trace_le (∑ a, (C a - D a)ᴴ * W * D a) Z
  have n1 : ‖∑ a, (C a)ᴴ * W * (C a - D a)‖ ≤ ‖W‖ * 1 * ε :=
    norm_sum_conj_le C (fun a => C a - D a) W 1 ε zero_le_one hε hC hΔ
  have n2 : ‖∑ a, (C a - D a)ᴴ * W * D a‖ ≤ ‖W‖ * ε * 1 :=
    norm_sum_conj_le (fun a => C a - D a) D W ε 1 hε zero_le_one hΔ hD
  have ht := traceNorm_nonneg Z
  have hW0 := norm_nonneg W
  have m1 : ‖∑ a, (C a)ᴴ * W * (C a - D a)‖ * traceNorm Z ≤ ε * traceNorm Z := by
    apply mul_le_mul_of_nonneg_right _ ht
    nlinarith
  have m2 : ‖∑ a, (C a - D a)ᴴ * W * D a‖ * traceNorm Z ≤ ε * traceNorm Z := by
    apply mul_le_mul_of_nonneg_right _ ht
    nlinarith
  linarith

theorem traceNorm_add_le (X Y : Matrix ι ι ℂ) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  apply traceNorm_le_of
  intro W hW
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := re_trace_le W X
  have h2 := re_trace_le W Y
  have := traceNorm_nonneg X
  have := traceNorm_nonneg Y
  have hW0 := norm_nonneg W
  nlinarith

theorem trace_psd_mul_nonneg (Y P : Matrix ι ι ℂ) (hY : Y.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Y * P).trace.re := by
  set hPh := hP.1
  set U := (hPh.eigenvectorUnitary : Matrix ι ι ℂ)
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


/-- matrix square root -/
noncomputable def rt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc Real.sqrt A

theorem rt_herm (A : Matrix ι ι ℂ) : (rt A)ᴴ = rt A := by
  have : IsSelfAdjoint (cfc Real.sqrt A) := cfc_predicate _ _
  exact this

theorem rt_mul_self (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : rt A * rt A = A := by
  unfold rt
  have hsa : IsSelfAdjoint A := hA.isHermitian
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  conv_rhs => rw [← cfc_id' ℝ A]
  apply cfc_congr
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]


theorem trace_mul_self_re (X : Matrix ι ι ℂ) :
    (X * Xᴴ).trace.re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem trace_ct_mul_self_re (Y : Matrix ι ι ℂ) :
    (Yᴴ * Y).trace.re = ∑ i, ∑ j, ‖Y j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Hilbert–Schmidt Cauchy–Schwarz -/
theorem hs_cs (X Y : Matrix ι ι ℂ) :
    ‖(X * Y).trace‖ ≤ Real.sqrt (X * Xᴴ).trace.re * Real.sqrt (Yᴴ * Y).trace.re := by
  rw [trace_mul_self_re, trace_ct_mul_self_re]
  have h1 : ‖(X * Y).trace‖ ≤ ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
      ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_mul]
  refine h1.trans ?_
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.2 p.1‖)
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_product, Finset.sum_product]

theorem one_sub_ct_mul_psd (W : Matrix ι ι ℂ) (hW : ‖W‖ ≤ 1) : (1 - Wᴴ * W).PosSemidef := by
  have hh : (1 - Wᴴ * W)ᴴ = 1 - Wᴴ * W := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh (fun v => ?_)
  have e : star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v) = (((vn v ^ 2 - vn (W *ᵥ v) ^ 2 : ℝ)) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      star_dot_conjTranspose_mulVec, dot_self, dot_self]
    push_cast; ring
  rw [e]
  have h1 := vn_mulVec W v
  have h0 := vn_nonneg (W *ᵥ v)
  have h0' := vn_nonneg v
  have : vn (W *ᵥ v) ≤ vn v := h1.trans (by nlinarith)
  have : (0 : ℝ) ≤ vn v ^ 2 - vn (W *ᵥ v) ^ 2 := by nlinarith
  exact_mod_cast this

theorem trace_contract (W ω : Matrix ι ι ℂ) (hW : ‖W‖ ≤ 1) (hω : ω.PosSemidef) :
    (ω * (Wᴴ * W)).trace.re ≤ ω.trace.re := by
  have h := trace_psd_mul_nonneg ω (1 - Wᴴ * W) hω (one_sub_ct_mul_psd W hW)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at h
  linarith

/-- trace norm of a Jordan product -/
theorem traceNorm_jop_le (ω B : Matrix ι ι ℂ) (hω : ω.PosSemidef) (hB : Bᴴ = B) :
    traceNorm ((1 / 2 : ℂ) • (ω * B + B * ω)) ≤
      Real.sqrt ω.trace.re * Real.sqrt (ω * B * B).trace.re := by
  obtain ⟨W, hW, hWY⟩ := exists_dual ((1 / 2 : ℂ) • (ω * B + B * ω))
  rw [← hWY]
  set R := rt ω
  have hR : Rᴴ = R := rt_herm ω
  have hRR : R * R = ω := rt_mul_self ω hω
  have hWn : ‖Wᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hW
  have hω' : ω = R * R := hRR.symm
  -- first term
  have t1 : ‖(W * (ω * B)).trace‖ ≤ Real.sqrt ω.trace.re * Real.sqrt (ω * B * B).trace.re := by
    have e : (W * (ω * B)).trace = ((W * R) * (R * B)).trace := by
      rw [hω']; simp only [Matrix.mul_assoc]
    rw [e]
    refine (hs_cs _ _).trans ?_
    have a1 : ((W * R) * (W * R)ᴴ).trace.re ≤ ω.trace.re := by
      rw [Matrix.conjTranspose_mul, hR]
      have : ((W * R) * (R * Wᴴ)).trace = (ω * (Wᴴ * W)).trace := by
        rw [hω']
        rw [show W * R * (R * Wᴴ) = W * (R * R * Wᴴ) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
      exact trace_contract W ω hW hω
    have a2 : ((R * B)ᴴ * (R * B)).trace.re = (ω * B * B).trace.re := by
      rw [Matrix.conjTranspose_mul, hR, hB]
      have : (B * R * (R * B)).trace = (ω * B * B).trace := by
        rw [hω', show B * R * (R * B) = B * (R * R * B) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
    rw [a2]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt a1) (Real.sqrt_nonneg _)
  -- second term
  have t2 : ‖(W * (B * ω)).trace‖ ≤ Real.sqrt ω.trace.re * Real.sqrt (ω * B * B).trace.re := by
    have e : (W * (B * ω)).trace = ((R * W) * (B * R)).trace := by
      rw [hω', show W * (B * (R * R)) = (W * B * R) * R by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine (hs_cs _ _).trans ?_
    have a1 : ((R * W) * (R * W)ᴴ).trace.re ≤ ω.trace.re := by
      rw [Matrix.conjTranspose_mul, hR]
      have : ((R * W) * (Wᴴ * R)).trace = (ω * (Wᴴᴴ * Wᴴ)).trace := by
        rw [Matrix.conjTranspose_conjTranspose, hω']
        rw [show R * W * (Wᴴ * R) = (R * W * Wᴴ) * R by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
      exact trace_contract Wᴴ ω hWn hω
    have a2 : ((B * R)ᴴ * (B * R)).trace.re = (ω * B * B).trace.re := by
      rw [Matrix.conjTranspose_mul, hR, hB]
      have : (R * B * (B * R)).trace = (ω * B * B).trace := by
        rw [hω', show R * B * (B * R) = (R * B * B) * R by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        try simp only [Matrix.mul_assoc]
      rw [this]
    rw [a2]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt a1) (Real.sqrt_nonneg _)
  have e : (W * ((1 / 2 : ℂ) • (ω * B + B * ω))).trace =
      (1 / 2 : ℂ) * ((W * (ω * B)).trace + (W * (B * ω)).trace) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, smul_eq_mul]
  rw [e]
  have hre : ((1 / 2 : ℂ) * ((W * (ω * B)).trace + (W * (B * ω)).trace)).re ≤
      (1 / 2) * (‖(W * (ω * B)).trace‖ + ‖(W * (B * ω)).trace‖) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.add_re]
    have := Complex.re_le_norm ((W * (ω * B)).trace)
    have := Complex.re_le_norm ((W * (B * ω)).trace)
    linarith
  linarith

end TN

namespace L12

open TN

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

/-- diagonal block -/
def blk (M : Matrix (X × E) (X × E) ℂ) (x : X) : Matrix E E ℂ := Matrix.of fun i j => M (x, i) (x, j)

theorem cqOp_mul (A B : X → Matrix E E ℂ) : cqOp A * cqOp B = cqOp (fun x => A x * B x) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.mul_apply, cqOp, Fintype.sum_prod_type]
  by_cases h : x = y
  · subst h
    simp only [if_true]
    rw [Finset.sum_eq_single x]
    · simp [Matrix.mul_apply]
    · intro b _ hb
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun k _ => ?_))
    by_cases h1 : x = b
    · subst h1; simp [h]
    · simp [h1]

theorem cqOp_add (A B : X → Matrix E E ℂ) : cqOp A + cqOp B = cqOp (fun x => A x + B x) := by
  ext a b; simp only [cqOp, Matrix.add_apply]; split_ifs <;> simp

theorem cqOp_sub (A B : X → Matrix E E ℂ) : cqOp A - cqOp B = cqOp (fun x => A x - B x) := by
  ext a b; simp only [cqOp, Matrix.sub_apply]; split_ifs <;> simp

theorem cqOp_smul (c : ℂ) (A : X → Matrix E E ℂ) : c • cqOp A = cqOp (fun x => c • A x) := by
  ext a b; simp only [cqOp, Matrix.smul_apply]; split_ifs <;> simp

theorem cqOp_ct (A : X → Matrix E E ℂ) : (cqOp A)ᴴ = cqOp (fun x => (A x)ᴴ) := by
  ext a b
  simp only [cqOp, Matrix.conjTranspose_apply]
  by_cases h : a.1 = b.1
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem kron_eq_cqOp (A : Matrix X X ℂ) (c : ℂ) (hA : A = c • 1) (M : Matrix E E ℂ) :
    A ⊗ₖ M = cqOp (fun _ => c • M) := by
  subst hA
  ext a b
  simp only [Matrix.kroneckerMap_apply, cqOp, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem trace_cqOp (A : X → Matrix E E ℂ) : (cqOp A).trace = ∑ x, (A x).trace := by
  simp only [Matrix.trace, Matrix.diag, cqOp, if_true, Fintype.sum_prod_type]

theorem trace_cqOp_mul (A : X → Matrix E E ℂ) (M : Matrix (X × E) (X × E) ℂ) :
    (cqOp A * M).trace = ∑ x, (A x * blk M x).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cqOp, blk, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [if_neg (Ne.symm hy)]
  · simp

theorem blk_cqOp (A : X → Matrix E E ℂ) (x : X) : blk (cqOp A) x = A x := by
  ext i j; simp [blk, cqOp]

theorem blk_jop (σ : Matrix E E ℂ) (M : Matrix (X × E) (X × E) ℂ) (x : X) :
    blk (Jop (cqOp (fun _ => σ)) M) x = Jop σ (blk M x) := by
  ext i j
  simp only [blk, Jop, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    cqOp, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, smul_eq_mul]
  congr 2
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero (fun k _ => ?_); rw [if_neg (Ne.symm hy)]
    · simp
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; refine Finset.sum_eq_zero (fun k _ => ?_); rw [if_neg hy]
    · simp

theorem blk_herm (M : Matrix (X × E) (X × E) ℂ) (hM : Mᴴ = M) (x : X) : (blk M x)ᴴ = blk M x := by
  ext i j
  have := congrFun (congrFun hM (x, i)) (x, j)
  simp only [Matrix.conjTranspose_apply] at this
  simp only [blk, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact this

theorem jop_cqOp (σ : Matrix E E ℂ) (B : X → Matrix E E ℂ) :
    Jop (cqOp (fun _ => σ)) (cqOp B) = cqOp (fun x => Jop σ (B x)) := by
  unfold Jop
  rw [cqOp_mul, cqOp_mul, cqOp_add, cqOp_smul]

theorem jop_sum_smul (σ : Matrix E E ℂ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A : ι → Matrix E E ℂ) :
    Jop σ (∑ x ∈ s, c x • A x) = ∑ x ∈ s, c x • Jop σ (A x) := by
  unfold Jop
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- the hashing coefficients -/
noncomputable def cR (f : X → Z) (x : X) (z : Z) : ℝ :=
  (if f x = z then 1 else 0) - 1 / (Fintype.card Z : ℝ)

theorem hashDiff_eq (f : X → Z) (R : X → Matrix E E ℂ) :
    hashDiff f R = cqOp (fun z => ∑ x, ((cR f x z : ℝ) : ℂ) • R x) := by
  unfold hashDiff
  rw [kron_eq_cqOp _ ((Fintype.card Z : ℂ)⁻¹) rfl, cqOp_sub]
  congr 1
  funext z
  simp only [hashOut, marg, cR, Finset.sum_filter, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  push_cast
  rw [sub_smul]
  congr 1
  · split_ifs <;> simp
  · rw [one_div]

theorem sum_cR (f : X → Z) (x : X) [Nonempty Z] : ∑ z, cR f x z = 0 := by
  simp only [cR, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  simp

theorem sum_cR_mul (f : X → Z) (x x' : X) [Nonempty Z] :
    ∑ z, cR f x z * cR f x' z = (if f x = f x' then 1 else 0) - 1 / (Fintype.card Z : ℝ) := by
  have hc : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ z, cR f x z * cR f x' z = (if f x = z then 1 else 0) * (if f x' = z then 1 else 0) -
      (1 / (Fintype.card Z : ℝ)) * (if f x = z then 1 else 0) -
      (1 / (Fintype.card Z : ℝ)) * (if f x' = z then 1 else 0) + (1 / (Fintype.card Z : ℝ)) ^ 2 := by
    intro z; simp only [cR]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e2 : ∑ z, (if f x = z then (1 : ℝ) else 0) * (if f x' = z then 1 else 0) =
      if f x = f x' then 1 else 0 := by
    rw [Finset.sum_eq_single (f x)]
    · by_cases h : f x = f x'
      · simp [h]
      · have h' : ¬ f x' = f x := fun e => h e.symm
        simp [h, h']
    · intro b _ hb
      have : ¬ f x = b := fun e => hb e.symm
      simp [this]
    · simp
  rw [e2]
  field_simp
  ring

theorem plusNorm_eq (Y : Matrix (Z × E) (Z × E) ℂ) (hY : Y.trace = 0) : plusNorm Y = (1 / 2) * traceNorm Y := by
  unfold plusNorm
  rw [hY, norm_zero, mul_zero, zero_add]

theorem trace_jop_mul_re (σ Zm : Matrix E E ℂ) : (Jop σ Zm * Zm).trace.re = (σ * Zm * Zm).trace.re := by
  unfold Jop
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, smul_eq_mul]
  have : (Zm * σ * Zm).trace = (σ * Zm * Zm).trace := by
    rw [Matrix.trace_mul_comm (Zm * σ) Zm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Zm * Zm) σ,
      Matrix.mul_assoc]
  rw [this, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [← two_mul]
  have h2 : (2 * (σ * Zm * Zm).trace).re = 2 * (σ * Zm * Zm).trace.re := by simp [Complex.mul_re]
  rw [h2]
  ring

theorem S_expand (σ : Matrix E E ℂ) (Zx : X → Matrix E E ℂ) (f : X → Z) :
    ∑ z, (σ * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x)).trace.re =
      ∑ x, ∑ x', (∑ z, cR f x z * cR f x' z) * (σ * Zx x * Zx x').trace.re := by
  have e : ∀ z, (σ * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x)).trace.re =
      ∑ x, ∑ x', cR f x z * cR f x' z * (σ * Zx x * Zx x').trace.re := by
    intro z
    have hm : σ * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) =
        ∑ x, ∑ x', ((cR f x z * cR f x' z : ℝ) : ℂ) • (σ * Zx x * Zx x') := by
      have hin : σ * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) = ∑ x, ((cR f x z : ℝ) : ℂ) • (σ * Zx x) := by
        rw [Matrix.mul_sum]; simp only [Matrix.mul_smul]
      rw [Matrix.mul_sum, hin]
      simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
      push_cast
      ring_nf
    rw [hm, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.sum_mul]

theorem expect_coef (F : HashFamily X Z) (hF : F.IsTwoStarUniversal) (x x' : X) [Nonempty Z] :
    ∑ f, F.w f * ((if f x = f x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) =
      if x = x' then 1 - 1 / (Fintype.card Z : ℝ) else 0 := by
  have h1 : ∑ f, F.w f * ((if f x = f x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) =
      ∑ f ∈ Finset.univ.filter (fun f : X → Z => f x = f x'), F.w f - 1 / (Fintype.card Z : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, F.sum_one, one_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_filter]
  rw [h1]
  by_cases hx : x = x'
  · subst hx
    simp only [Finset.filter_true, if_true, F.sum_one]
  · rw [hF x x' hx, if_neg hx, sub_self]

/-- the averaged Bures square -/
theorem expect_S (F : HashFamily X Z) (hF : F.IsTwoStarUniversal) [Nonempty Z]
    (σ : Matrix E E ℂ) (Zx : X → Matrix E E ℂ) :
    ∑ f, F.w f * ∑ z, (σ * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x)).trace.re =
      (1 - 1 / (Fintype.card Z : ℝ)) * ∑ x, (σ * Zx x * Zx x).trace.re := by
  calc ∑ f, F.w f * ∑ z, (σ * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x)).trace.re
      = ∑ f, F.w f * ∑ x, ∑ x', ((if f x = f x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) *
          (σ * Zx x * Zx x').trace.re := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [S_expand]
        simp only [sum_cR_mul]
    _ = ∑ x, ∑ x', (∑ f, F.w f * ((if f x = f x' then 1 else 0) - 1 / (Fintype.card Z : ℝ))) *
          (σ * Zx x * Zx x').trace.re := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        ring
    _ = ∑ x, ∑ x', (if x = x' then 1 - 1 / (Fintype.card Z : ℝ) else 0) * (σ * Zx x * Zx x').trace.re := by
        simp only [expect_coef F hF]
    _ = (1 - 1 / (Fintype.card Z : ℝ)) * ∑ x, (σ * Zx x * Zx x).trace.re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
        · simp

theorem tn_hash_le (σ : Matrix E E ℂ) (hσ : IsState σ) (R : X → Matrix E E ℂ) (Zx : X → Matrix E E ℂ)
    (hZx : ∀ x, (Zx x)ᴴ = Zx x) (hRZ : ∀ x, R x = Jop σ (Zx x)) (f : X → Z) :
    traceNorm (hashDiff f R) ≤ Real.sqrt (Fintype.card Z : ℝ) *
      Real.sqrt (∑ z, (σ * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x) * (∑ x, ((cR f x z : ℝ) : ℂ) • Zx x)).trace.re) := by
  set B : Z → Matrix E E ℂ := fun z => ∑ x, ((cR f x z : ℝ) : ℂ) • Zx x with hBdef
  have hY : hashDiff f R = Jop (cqOp (fun _ : Z => σ)) (cqOp B) := by
    rw [hashDiff_eq, jop_cqOp]
    congr 1
    funext z
    simp only [hBdef, jop_sum_smul, hRZ]
  have hBh : (cqOp B)ᴴ = cqOp B := by
    rw [cqOp_ct]
    congr 1
    funext z
    simp only [hBdef, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hZx, Complex.star_def,
      Complex.conj_ofReal]
  have hω : (cqOp (fun _ : Z => σ)).PosSemidef := by
    have h := Matrix.PosSemidef.kronecker (Matrix.PosSemidef.one (n := Z) (R := ℂ)) hσ.1
    rw [kron_eq_cqOp (1 : Matrix Z Z ℂ) 1 (by simp)] at h
    simpa using h
  rw [hY]
  unfold Jop
  refine (traceNorm_jop_le _ _ hω hBh).trans (le_of_eq ?_)
  congr 1
  · rw [trace_cqOp]
    simp [hσ.2]
  · rw [cqOp_mul, cqOp_mul, trace_cqOp, Complex.re_sum]

theorem S_nonneg (σ : Matrix E E ℂ) (hσ : σ.PosSemidef) (B : Matrix E E ℂ) (hB : Bᴴ = B) :
    0 ≤ (σ * B * B).trace.re := by
  have h := trace_psd_mul_nonneg σ (Bᴴ * B) hσ (Matrix.posSemidef_conjTranspose_mul_self B)
  rw [hB, ← Matrix.mul_assoc] at h
  exact h

theorem trace_hashDiff [Nonempty Z] (f : X → Z) (R : X → Matrix E E ℂ) : (hashDiff f R).trace = 0 := by
  rw [hashDiff_eq, trace_cqOp]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_cR, Complex.ofReal_zero, zero_mul]

theorem hashDiff_zero_of_card (f : X → Z) (R : X → Matrix E E ℂ) (h1 : Fintype.card Z = 1) :
    hashDiff f R = 0 := by
  rw [hashDiff_eq]
  have hsub : Subsingleton Z := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  have hc : ∀ x z, cR f x z = 0 := by
    intro x z
    simp only [cR, h1, Nat.cast_one, div_one]
    rw [if_pos (Subsingleton.elim _ _)]
    ring
  ext a b
  simp only [cqOp, hc, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, Matrix.zero_apply]
  split_ifs <;> rfl

theorem jensen_sqrt {ι : Type*} [Fintype ι] (w S : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hS : ∀ i, 0 ≤ S i) : ∑ i, w i * Real.sqrt (S i) ≤ Real.sqrt (∑ i, w i * S i) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (S i))
  have e1 : ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (S i)) = ∑ i, w i * Real.sqrt (S i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∑ i, Real.sqrt (w i) ^ 2 = 1 := by
    rw [← hw1]; exact Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hw i))
  have e3 : ∑ i, (Real.sqrt (w i) * Real.sqrt (S i)) ^ 2 = ∑ i, w i * S i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hS i)]
  rw [e1, e2, e3, Real.sqrt_one, one_mul] at h
  exact h

end L12

/-- **Lemma 12** (Tightened leftover hash lemma; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 12,
p. 24). For any classical–quantum Hermitian operator `R_XE = Σ_x |x⟩⟨x| ⊗ R_{E,x}` (each `R_{E,x}`
Hermitian), any state `σ_E` and any 2*-universal family of hash functions `f : X → Z` (`|Z| ≥ 1`):
`𝔼_f ‖R^f_ZE - 𝟙_Z/|Z| ⊗ R_E‖₊ ≤ ½ √(|Z| - 1) ‖R_XE‖_{𝟙_X ⊗ σ_E}` (85), with the Bures seminorm
`‖R‖_σ = √(Tr R 𝒥_σ^{-1}(R))` (`+∞` off `ran 𝒥_σ`). -/
theorem solution {X E Z : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (R : X → Matrix E E ℂ) (hR : ∀ x, (R x).IsHermitian)
    (σ : Matrix E E ℂ) (hσ : IsState σ)
    (F : HashFamily X Z) (hF : F.IsTwoStarUniversal) :
    ENNReal.ofReal (F.expect fun f => plusNorm (hashDiff f R)) ≤
      ENNReal.ofReal ((1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) - 1)) *
        buresNorm ((1 : Matrix X X ℂ) ⊗ₖ σ) (cqOp R)
:= by
  have hZpos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hkr : ((1 : Matrix X X ℂ) ⊗ₖ σ) = cqOp (fun _ => σ) := by
    rw [L12.kron_eq_cqOp (1 : Matrix X X ℂ) 1 (by simp)]
    simp
  by_cases hpre : ∃ Zt : Matrix (X × E) (X × E) ℂ, Zt.IsHermitian ∧
      Jop ((1 : Matrix X X ℂ) ⊗ₖ σ) Zt = cqOp R
  · have hZt := hpre.choose_spec
    set Zt := hpre.choose with hZtdef
    set Zx : X → Matrix E E ℂ := fun x => L12.blk Zt x with hZxdef
    have hZx : ∀ x, (Zx x)ᴴ = Zx x := fun x => L12.blk_herm Zt hZt.1 x
    have hRZ : ∀ x, R x = Jop σ (Zx x) := by
      intro x
      have := congrArg (fun M => L12.blk M x) hZt.2
      rw [hkr, L12.blk_jop, L12.blk_cqOp] at this
      exact this.symm
    set N := ∑ x, (σ * Zx x * Zx x).trace.re with hNdef
    have hN : (cqOp R * Zt).trace.re = N := by
      rw [L12.trace_cqOp_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hRZ x, L12.trace_jop_mul_re]
    have hN0 : 0 ≤ N := Finset.sum_nonneg (fun x _ => L12.S_nonneg σ hσ.1 _ (hZx x))
    have hbn : buresNorm ((1 : Matrix X X ℂ) ⊗ₖ σ) (cqOp R) = ENNReal.ofReal (Real.sqrt N) := by
      unfold buresNorm buresSq
      rw [dif_pos hpre, ← hZtdef, hN, Real.sqrt_eq_rpow,
        ENNReal.ofReal_rpow_of_nonneg hN0 (by norm_num)]
    have hc0 : 0 ≤ (1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) - 1) := by positivity
    rw [hbn, ← ENNReal.ofReal_mul hc0]
    apply ENNReal.ofReal_le_ofReal
    set S : (X → Z) → ℝ := fun f => ∑ z, (σ * (∑ x, ((L12.cR f x z : ℝ) : ℂ) • Zx x) *
      (∑ x, ((L12.cR f x z : ℝ) : ℂ) • Zx x)).trace.re with hSdef
    have hBh : ∀ (f : X → Z) (z : Z), (∑ x, ((L12.cR f x z : ℝ) : ℂ) • Zx x)ᴴ = ∑ x, ((L12.cR f x z : ℝ) : ℂ) • Zx x := by
      intro f z
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hZx, Complex.star_def,
        Complex.conj_ofReal]
    have hS0 : ∀ f, 0 ≤ S f := fun f => Finset.sum_nonneg (fun z _ => L12.S_nonneg σ hσ.1 _ (hBh f z))
    have hterm : ∀ f, plusNorm (hashDiff f R) ≤
        (1 / 2) * (Real.sqrt (Fintype.card Z : ℝ) * Real.sqrt (S f)) := by
      intro f
      rw [L12.plusNorm_eq _ (L12.trace_hashDiff f R)]
      exact mul_le_mul_of_nonneg_left (L12.tn_hash_le σ hσ R Zx hZx hRZ f) (by norm_num)
    have hES : ∑ f, F.w f * S f = (1 - 1 / (Fintype.card Z : ℝ)) * N := L12.expect_S F hF σ Zx
    unfold HashFamily.expect
    calc ∑ f, F.w f * plusNorm (hashDiff f R)
        ≤ ∑ f, F.w f * ((1 / 2) * (Real.sqrt (Fintype.card Z : ℝ) * Real.sqrt (S f))) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hterm f) (F.nonneg f))
      _ = (1 / 2) * Real.sqrt (Fintype.card Z : ℝ) * ∑ f, F.w f * Real.sqrt (S f) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          ring
      _ ≤ (1 / 2) * Real.sqrt (Fintype.card Z : ℝ) * Real.sqrt (∑ f, F.w f * S f) := by
          apply mul_le_mul_of_nonneg_left (L12.jensen_sqrt _ _ F.nonneg F.sum_one hS0)
          positivity
      _ = (1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) - 1) * Real.sqrt N := by
          rw [hES, mul_assoc, ← Real.sqrt_mul hZpos.le, mul_assoc, ← Real.sqrt_mul' _ hN0]
          congr 2
          field_simp
  · have hbt : buresNorm ((1 : Matrix X X ℂ) ⊗ₖ σ) (cqOp R) = ⊤ := by
      unfold buresNorm buresSq
      rw [dif_neg hpre]
      exact ENNReal.top_rpow_of_pos (by norm_num)
    rw [hbt]
    by_cases hZ1 : Fintype.card Z = 1
    · have h0 : ∀ f, hashDiff f R = 0 := fun f => L12.hashDiff_zero_of_card f R hZ1
      have hp0 : plusNorm (0 : Matrix (Z × E) (Z × E) ℂ) = 0 := by
        simp [plusNorm, traceNorm]
      simp [HashFamily.expect, h0, hp0]
    · have h2 : (2 : ℝ) ≤ Fintype.card Z := by
        have : 1 ≤ Fintype.card Z := Fintype.card_pos
        have : 2 ≤ Fintype.card Z := by omega
        exact_mod_cast this
      have hpos : 0 < (1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) - 1) := by
        have : 0 < Real.sqrt ((Fintype.card Z : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
        positivity
      rw [ENNReal.mul_top (by simpa using hpos)]
      exact le_top
