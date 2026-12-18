-- Prove2me | solution 1 for LindbladShallow.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:20:41.085908+00:00
-- url     : https://prove2.me/submissions/1b281b64-0d3e-41ed-b21c-55f8645956ea

import Mathlib
import Definitions.hex_1a.hex_03.Def_LindbladShallow_gksl

open scoped Matrix ComplexOrder ENNReal

open LindbladShallow

namespace TN

open QAlgorithms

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

end TN

namespace KR

open TN QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `I_r ⊗ M` -/
def tildeK (r : ℕ) (M : Matrix S S ℂ) : Matrix (Fin r × S) (Fin r × S) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

theorem tildeK_mulVec (r : ℕ) (M : Matrix S S ℂ) (x : Fin r × S → ℂ) (p : Fin r × S) :
    (tildeK r M *ᵥ x) p = (M *ᵥ fun j => x (p.1, j)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, tildeK, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem kraus_vn_sq {m : ℕ} (E : Fin m → Matrix S S ℂ) (hE : ∑ j, (E j)ᴴ * E j = 1) (y : S → ℂ) :
    ∑ j, vn (E j *ᵥ y) ^ 2 = vn y ^ 2 := by
  have h : ∀ v : S → ℂ, ((vn v ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => (dot_self v).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, h y]
  simp only [h]
  have : ∑ j, star (E j *ᵥ y) ⬝ᵥ (E j *ᵥ y) = star y ⬝ᵥ ((∑ j, (E j)ᴴ * E j) *ᵥ y) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec]
  rw [this, hE, Matrix.one_mulVec]

theorem tildeK_sq (r : ℕ) {m : ℕ} (E : Fin m → Matrix S S ℂ) (hE : ∑ j, (E j)ᴴ * E j = 1)
    (x : Fin r × S → ℂ) : ∑ j, vn (tildeK r (E j) *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2 := by
  rw [one_pow, one_mul]
  simp only [vn_sq, tildeK_mulVec]
  apply le_of_eq
  calc ∑ j, ∑ p : Fin r × S, ‖(E j *ᵥ fun k => x (p.1, k)) p.2‖ ^ 2
      = ∑ p1 : Fin r, ∑ j, ∑ i : S, ‖(E j *ᵥ fun k => x (p1, k)) i‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun p1 _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ p1 : Fin r, ∑ i : S, ‖x (p1, i)‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun p1 _ => ?_)
        have := kraus_vn_sq E hE (fun k => x (p1, k))
        simp only [vn_sq] at this
        exact this
    _ = ∑ p : Fin r × S, ‖x p‖ ^ 2 := by rw [Fintype.sum_prod_type]

theorem idTensor_kraus (r : ℕ) {m : ℕ} (E : Fin m → Matrix S S ℂ) (Z : Matrix (Fin r × S) (Fin r × S) ℂ) :
    idTensorSuperop (R := Fin r) (krausApply E) Z = ∑ j, tildeK r (E j) * Z * (tildeK r (E j))ᴴ := by
  ext p q
  simp only [idTensorSuperop, krausApply, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tildeK, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hst : ∀ (x : Fin r) (x1 : S), star (if q.1 = x then E j q.2 x1 else 0) =
      if q.1 = x then star (E j q.2 x1) else 0 := by
    intro x x1; split_ifs <;> simp
  have inner : ∀ (x : Fin r) (x1 : S), (∑ x2 : Fin r, ∑ x3 : S, (if p.1 = x2 then E j p.2 x3 else 0) *
      Z (x2, x3) (x, x1)) = ∑ x3 : S, E j p.2 x3 * Z (p.1, x3) (x, x1) := by
    intro x x1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x3 _ => ?_)
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have outer : ∀ G : Fin r → S → ℂ, (∑ x : Fin r, ∑ x1 : S, (if q.1 = x then G x x1 else 0)) =
      ∑ x1 : S, G q.1 x1 := by
    intro G
    rw [Finset.sum_eq_single q.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [inner, hst, mul_ite, mul_zero]
  rw [outer]


theorem tildeK_norm_sq (r : ℕ) (M : Matrix S S ℂ) (x : Fin r × S → ℂ) :
    vn (tildeK r M *ᵥ x) ^ 2 ≤ ‖M‖ ^ 2 * vn x ^ 2 := by
  simp only [vn_sq, tildeK_mulVec]
  have h1 : ∀ p1 : Fin r, ∑ i : S, ‖(M *ᵥ fun j => x (p1, j)) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, ‖x (p1, j)‖ ^ 2 := by
    intro p1
    have h := vn_mulVec M (fun j => x (p1, j))
    have h0 := vn_nonneg (M *ᵥ fun j => x (p1, j))
    have h2 : vn (M *ᵥ fun j => x (p1, j)) ^ 2 ≤ (‖M‖ * vn (fun j => x (p1, j))) ^ 2 := by gcongr
    rw [vn_sq, mul_pow, vn_sq] at h2
    exact h2
  calc ∑ p : Fin r × S, ‖(M *ᵥ fun j => x (p.1, j)) p.2‖ ^ 2
      = ∑ p1 : Fin r, ∑ i : S, ‖(M *ᵥ fun j => x (p1, j)) i‖ ^ 2 := by rw [Fintype.sum_prod_type]
    _ ≤ ∑ p1 : Fin r, ‖M‖ ^ 2 * ∑ j, ‖x (p1, j)‖ ^ 2 := Finset.sum_le_sum (fun p1 _ => h1 p1)
    _ = ‖M‖ ^ 2 * ∑ p : Fin r × S, ‖x p‖ ^ 2 := by rw [← Finset.mul_sum, Fintype.sum_prod_type]

theorem tildeK_sub (r : ℕ) (M N : Matrix S S ℂ) : tildeK r M - tildeK r N = tildeK r (M - N) := by
  ext p q
  simp only [tildeK, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem conj_eq_kraus (M : Matrix S S ℂ) : conjSuperop M = krausApply (fun _ : Fin 1 => M) := by
  funext ρ
  simp [conjSuperop, krausApply]

theorem dnorm_conj_sub (C E : Matrix S S ℂ) (hC : Cᴴ * C = 1) (hE : Eᴴ * E = 1) :
    dnorm (conjSuperop C - conjSuperop E) ≤ ENNReal.ofReal (2 * ‖C - E‖) := by
  unfold dnorm
  refine iSup_le (fun r => iSup_le (fun _ => iSup_le (fun Z => iSup_le (fun _ => ?_))))
  apply ENNReal.ofReal_le_ofReal
  have key : traceNorm (idTensorSuperop (R := Fin r) (conjSuperop C - conjSuperop E) Z) ≤
      2 * ‖C - E‖ * traceNorm Z := by
    have e : idTensorSuperop (R := Fin r) (conjSuperop C - conjSuperop E) Z =
        idTensorSuperop (R := Fin r) (conjSuperop C) Z - idTensorSuperop (R := Fin r) (conjSuperop E) Z := by
      ext p q; rfl
    rw [e, conj_eq_kraus, conj_eq_kraus, idTensor_kraus, idTensor_kraus]
    have hKC : ∑ j : Fin 1, ((fun _ : Fin 1 => C) j)ᴴ * (fun _ : Fin 1 => C) j = 1 := by simp [hC]
    have hKE : ∑ j : Fin 1, ((fun _ : Fin 1 => E) j)ᴴ * (fun _ : Fin 1 => E) j = 1 := by simp [hE]
    apply traceNorm_kraus_sub_le (fun j => tildeK r ((fun _ : Fin 1 => C) j))
      (fun j => tildeK r ((fun _ : Fin 1 => E) j)) ‖C - E‖ (norm_nonneg _)
    · exact tildeK_sq r _ hKC
    · exact tildeK_sq r _ hKE
    · intro x
      simp only [tildeK_sub, Finset.univ_unique, Finset.sum_singleton]
      exact tildeK_norm_sq r (C - E) x
  exact div_le_of_le_mul₀ (traceNorm_nonneg Z) (mul_nonneg zero_le_two (norm_nonneg _)) key

end KR

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma sum_jblock (J : Matrix (Fin d × σ) σ ℂ) :
    ∑ μ, (jblock J μ)ᴴ * jblock J μ = Jᴴ * J := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, jblock,
    Matrix.of_apply, Fintype.sum_prod_type]

lemma vn_le_N1 (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) (v : σ → ℂ) :
    vn v ≤ vn ((1 + (c : ℂ) • (Jᴴ * J)) *ᵥ v) := by
  set N := (1 : Matrix σ σ ℂ) + (c : ℂ) • (Jᴴ * J)
  have h1 : star v ⬝ᵥ (N *ᵥ v) = star v ⬝ᵥ v + (c : ℂ) * (star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)) := by
    simp only [N, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec]
  rw [dot_self, dot_self] at h1
  have h2 : (star v ⬝ᵥ (N *ᵥ v)).re = vn v ^ 2 + c * vn (J *ᵥ v) ^ 2 := by
    rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  have h3 : (star v ⬝ᵥ (N *ᵥ v)).re ≤ vn v * vn (N *ᵥ v) :=
    (Complex.re_le_norm _).trans (norm_dot_le _ _)
  have h4 : vn v ^ 2 ≤ vn v * vn (N *ᵥ v) := by
    nlinarith [mul_nonneg hc (sq_nonneg (vn (J *ᵥ v)))]
  have h5 := vn_nonneg v
  have h6 := vn_nonneg (N *ᵥ v)
  rcases eq_or_lt_of_le h5 with h | h
  · rw [← h]; exact h6
  · nlinarith

lemma isUnit_N1 (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) :
    IsUnit (1 + (c : ℂ) • (Jᴴ * J)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + (c : ℂ) • (Jᴴ * J)) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
  have h1 := vn_le_N1 J c hc (v - w)
  rw [h0] at h1
  have h2 : vn (0 : σ → ℂ) = 0 := by unfold vn; simp
  rw [h2] at h1
  have h3 : vn (v - w) = 0 := le_antisymm h1 (vn_nonneg _)
  have h4 : ∑ k, ‖(v - w) k‖ ^ 2 = 0 := by rw [← vn_sq, h3]; ring
  funext k
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(v - w) i‖)).mp h4 k
    (Finset.mem_univ k)
  have : (v - w) k = 0 := by simpa using h5
  exact sub_eq_zero.mp this

lemma norm_R_le (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖(1 + (c : ℂ) • (Jᴴ * J))⁻¹‖ ≤ 1 := by
  refine opNorm_le_of_vn _ 1 zero_le_one fun w => ?_
  have h1 := vn_le_N1 J c hc ((1 + (c : ℂ) • (Jᴴ * J))⁻¹ *ᵥ w)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_N1 J c hc), Matrix.one_mulVec] at h1
  linarith

lemma R_herm (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) :
    ((1 + (c : ℂ) • (Jᴴ * J))⁻¹)ᴴ = (1 + (c : ℂ) • (Jᴴ * J))⁻¹ := by
  have hH : (1 + (c : ℂ) • (Jᴴ * J)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp
  exact hH.inv.eq

lemma norm_one_sub_R (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖1 - (1 + (c : ℂ) • (Jᴴ * J))⁻¹‖ ≤ c * ‖Jᴴ * J‖ := by
  set N := (1 : Matrix σ σ ℂ) + (c : ℂ) • (Jᴴ * J)
  have hNR : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N (isUnit_N1 J c hc)
  have e : (1 : Matrix σ σ ℂ) - N⁻¹ = ((c : ℂ) • (Jᴴ * J)) * N⁻¹ := by
    calc (1 : Matrix σ σ ℂ) - N⁻¹ = N * N⁻¹ - N⁻¹ := by rw [hNR]
      _ = ((c : ℂ) • (Jᴴ * J)) * N⁻¹ := by
        simp only [N, Matrix.add_mul, Matrix.one_mul]; abel
  rw [e]
  calc ‖((c : ℂ) • (Jᴴ * J)) * N⁻¹‖ ≤ ‖(c : ℂ) • (Jᴴ * J)‖ * ‖N⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(c : ℂ) • (Jᴴ * J)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_R_le J c hc) (norm_nonneg _)
    _ = c * ‖Jᴴ * J‖ := by
        rw [mul_one, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section Cay
variable {T : Type*} [Fintype T] [DecidableEq T]

lemma vn_eq_zero {κ : Type*} [Fintype κ] (v : κ → ℂ) (h : vn v = 0) : v = 0 := by
  have h2 : ∑ k, ‖v k‖ ^ 2 = 0 := by rw [← vn_sq, h]; ring
  funext k
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h2 k
    (Finset.mem_univ k)
  simpa using h3

lemma vn_le_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) (v : T → ℂ) :
    vn v ≤ vn ((1 + (Complex.I / 2) • A) *ᵥ v) := by
  set N : Matrix T T ℂ := 1 + (Complex.I / 2) • A with hN
  have hNN : Nᴴ * N = 1 + ((1 / 4 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hN, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hA.eq]
    have hc : star (Complex.I / 2) = -(Complex.I / 2) := by
      simp [Complex.ext_iff]; norm_num
    rw [hc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I / 2 * -(Complex.I / 2) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast
      rw [show Complex.I / 2 * -(Complex.I / 2) = -(Complex.I * Complex.I) / 4 by ring,
        Complex.I_mul_I]
      ring
    rw [hI, neg_smul]
    abel
  have h1 : star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = star v ⬝ᵥ v +
      ((1 / 4 : ℝ) : ℂ) * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    rw [← star_dot_conjTranspose_mulVec, Matrix.mulVec_mulVec, hNN, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec, smul_eq_mul]
  rw [dot_self, dot_self, dot_self] at h1
  have h2 : vn (N *ᵥ v) ^ 2 = vn v ^ 2 + (1 / 4) * vn (A *ᵥ v) ^ 2 := by
    have := h1
    exact_mod_cast this
  have h3 : vn v ^ 2 ≤ vn (N *ᵥ v) ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (vn (A *ᵥ v))]
  exact (pow_le_pow_iff_left₀ (vn_nonneg v) (vn_nonneg _) two_ne_zero).mp h3

lemma isUnit_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    IsUnit (1 + (Complex.I / 2) • A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + (Complex.I / 2) • A) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hvw
  have h1 := vn_le_cayley_den A hA (v - w)
  rw [h0] at h1
  have h2 : vn (0 : T → ℂ) = 0 := by unfold vn; simp
  rw [h2] at h1
  have h3 : vn (v - w) = 0 := le_antisymm h1 (vn_nonneg _)
  exact sub_eq_zero.mp (vn_eq_zero _ h3)

end Cay

section Occ
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma occ_zero : occ (0 : Fin (d + 1)) = none := rfl

lemma occ_succ (k : Fin d) : occ k.succ = some k := rfl

lemma gJ_isHermitian (J : Matrix (Fin d × σ) σ ℂ) : (gJ J).IsHermitian := by
  ext ⟨i, μ⟩ ⟨j, ν⟩
  simp only [Matrix.conjTranspose_apply, gJ, Matrix.of_apply]
  cases μ using Fin.cases <;> cases ν using Fin.cases <;> simp [occ_zero, occ_succ]

end Occ

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- `R_h = (I + hA_J/4)⁻¹`. -/
noncomputable def Rm (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix σ σ ℂ :=
  (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J))⁻¹

/-- The coefficient `−i√h/2`. -/
noncomputable def cq (h : ℝ) : ℂ := -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2)

/-- The vacuum column of `(I + i√h G_J/2)⁻¹`. -/
noncomputable def Cand (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix (σ × Fin (d + 1)) σ ℂ :=
  Matrix.of fun p j => Fin.cases (motive := fun _ => ℂ) (Rm J h p.1 j)
    (fun μ => cq h * (jblock J μ * Rm J h) p.1 j) p.2

lemma Cand_zero (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) :
    Cand J h (i, 0) j = Rm J h i j := by
  simp [Cand]

lemma Cand_succ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) (μ : Fin d) :
    Cand J h (i, μ.succ) j = cq h * (jblock J μ * Rm J h) i j := by
  simp [Cand]

lemma gJ_mul_Cand_zero (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) :
    (gJ J * Cand J h) (i, 0) j = cq h * ((Jᴴ * J) * Rm J h) i j := by
  rw [← sum_jblock, Matrix.sum_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.sum_apply, Finset.mul_sum]
  have hL : (gJ J * Cand J h) (i, 0) j =
      ∑ l : σ, ∑ k : Fin d, star (J (k, l) i) * (cq h * (jblock J k * Rm J h) l j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fin.sum_univ_succ, Cand_zero]
    simp only [Cand_succ, gJ, Matrix.of_apply, occ_zero, occ_succ, zero_mul, zero_add]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.conjTranspose_apply, jblock, Matrix.of_apply]
  ring

lemma gJ_mul_Cand_succ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) (μ : Fin d) :
    (gJ J * Cand J h) (i, μ.succ) j = (jblock J μ * Rm J h) i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, Cand_zero, Cand_succ]
  simp only [gJ, Matrix.of_apply, occ_zero, occ_succ, zero_mul, Finset.sum_const_zero,
    add_zero, jblock]

lemma N_mul_Cand (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    (1 + (Complex.I / 2) • (((Real.sqrt h : ℝ) : ℂ) • gJ J)) * Cand J h =
      vacIso (S := σ) (0 : Fin (d + 1)) := by
  have hu := isUnit_N1 J (h / 4) (by linarith)
  have hR := Matrix.mul_nonsing_inv (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) hu
  have hcoef : Complex.I / 2 * (((Real.sqrt h : ℝ) : ℂ) * cq h) = ((h / 4 : ℝ) : ℂ) := by
    unfold cq
    have hs : ((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    have : Complex.I / 2 * (((Real.sqrt h : ℝ) : ℂ) * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2))
        = -(Complex.I * Complex.I) * (((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ)) / 4 := by
      ring
    rw [this, hs, Complex.I_mul_I]
    push_cast
    ring
  ext ⟨i, ν⟩ j
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  cases ν using Fin.cases with
  | zero =>
    rw [Cand_zero, gJ_mul_Cand_zero, ← mul_assoc, ← mul_assoc, mul_assoc (Complex.I / 2), hcoef]
    have e := congrFun (congrFun hR i) j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at e
    unfold Rm
    rw [e]
    simp [vacIso, Matrix.one_apply]
  | succ μ =>
    rw [Cand_succ, gJ_mul_Cand_succ]
    have : vacIso (S := σ) (0 : Fin (d + 1)) (i, μ.succ) j = 0 := by
      simp [vacIso, Fin.succ_ne_zero]
    rw [this]
    unfold cq
    ring

lemma cayleyJ_eq (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    cayleyJ h J * vacIso (S := σ) (0 : Fin (d + 1)) =
      (2 : ℂ) • Cand J h - vacIso (S := σ) (0 : Fin (d + 1)) := by
  set A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ := ((Real.sqrt h : ℝ) : ℂ) • gJ J with hA
  have hAH : A.IsHermitian := by
    rw [hA, Matrix.IsHermitian, Matrix.conjTranspose_smul, (gJ_isHermitian J).eq]
    simp
  set N : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ := 1 + (Complex.I / 2) • A with hN
  have hu := isUnit_cayley_den A hAH
  have hNB : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hu
  have hBN : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hu
  have hW : cayleyJ h J = (2 : ℂ) • N⁻¹ - 1 := by
    show cayley A = _
    unfold cayley
    have : (1 : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) - (Complex.I / 2) • A =
        (2 : ℂ) • 1 - N := by
      rw [hN, two_smul]; abel
    rw [this, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hNB]
  have hC : N⁻¹ * vacIso (S := σ) (0 : Fin (d + 1)) = Cand J h := by
    rw [← N_mul_Cand J h hh, ← Matrix.mul_assoc, hBN, Matrix.one_mul]
  rw [hW, Matrix.sub_mul, Matrix.smul_mul, hC, Matrix.one_mul]

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- `Tr_A(E Z E†) = Σ_a K_a Z K_a†` with `K_a = (I ⊗ ⟨a|)E`. -/
lemma isoChannel_eq_kraus {A : Type*} [Fintype A] (E : Matrix (σ × A) σ ℂ) (Z : Matrix σ σ ℂ) :
    isoChannel E Z = ∑ a : A, (Matrix.of fun i k => E (i, a) k) * Z *
      (Matrix.of fun i k => E (i, a) k)ᴴ := by
  ext i j
  simp only [isoChannel, ptrace, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- The vacuum Kraus operator `K₀ = 2R_h − I`. -/
noncomputable def K0 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix σ σ ℂ := (2 : ℂ) • Rm J h - 1

/-- The jump Kraus operators `K_µ = −i√h L_µ R_h`. -/
noncomputable def Kμ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (μ : Fin d) : Matrix σ σ ℂ :=
  (2 * cq h) • (jblock J μ * Rm J h)

lemma reducedJ_eq (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (Z : Matrix σ σ ℂ) :
    reducedJ h J Z = K0 J h * Z * (K0 J h)ᴴ + ∑ μ, Kμ J h μ * Z * (Kμ J h μ)ᴴ := by
  have hdef : reducedJ h J Z = isoChannel (cayleyJ h J * vacIso (S := σ) (0 : Fin (d + 1))) Z := rfl
  rw [hdef, cayleyJ_eq J h hh, isoChannel_eq_kraus, Fin.sum_univ_succ]
  have h0 : (Matrix.of fun i k => ((2 : ℂ) • Cand J h - vacIso (S := σ) (0 : Fin (d + 1))) (i, 0) k)
      = K0 J h := by
    ext i k
    simp [K0, Cand_zero, vacIso, Matrix.one_apply]
  have hs : ∀ μ : Fin d, (Matrix.of fun i k =>
      ((2 : ℂ) • Cand J h - vacIso (S := σ) (0 : Fin (d + 1))) (i, μ.succ) k) = Kμ J h μ := by
    intro μ
    ext i k
    simp [Kμ, Cand_succ, vacIso, Fin.succ_ne_zero, mul_assoc]
  rw [h0]
  simp only [hs]

lemma Rm_mul (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    Rm J h * (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_N1 J (h / 4) (by linarith))

lemma mul_Rm (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) * Rm J h = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_N1 J (h / 4) (by linarith))

lemma jumpSup_apply (L Y : Matrix σ σ ℂ) :
    jumpSup L Y = L * Y * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * Y + Y * (Lᴴ * L)) := by
  simp only [jumpSup, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply]
  simp only [Matrix.mul_assoc]

lemma dissJ_apply (J : Matrix (Fin d × σ) σ ℂ) (Y : Matrix σ σ ℂ) :
    dissJ J Y = ∑ μ, jblock J μ * Y * (jblock J μ)ᴴ -
      (1 / 2 : ℂ) • ((Jᴴ * J) * Y + Y * (Jᴴ * J)) := by
  rw [dissJ, LinearMap.sum_apply]
  simp only [jumpSup_apply]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Matrix.sum_mul,
    ← Matrix.mul_sum, sum_jblock]

/-- **Eq. (57)**: `Φ_{J,h} = id + h 𝒟_J S_{R_h}`. -/
theorem part1 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (Z : Matrix σ σ ℂ) :
    reducedJ h J Z = Z + (h : ℂ) • dissJ J (Rm J h * Z * Rm J h) := by
  rw [reducedJ_eq J h hh, dissJ_apply]
  set R := Rm J h with hRdef
  set A := Jᴴ * J with hAdef
  set Ac : Matrix σ σ ℂ := ((h / 4 : ℝ) : ℂ) • A with hAc
  set Y := R * Z * R with hY
  have hRN : R * (1 + Ac) = 1 := Rm_mul J h hh
  have hNR : (1 + Ac) * R = 1 := mul_Rm J h hh
  have hRH : Rᴴ = R := R_herm J (h / 4)
  have hZ : Z = (1 + Ac) * Y * (1 + Ac) := by
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hNR, Matrix.one_mul, Matrix.mul_assoc,
      hRN, Matrix.mul_one]
  have hK0H : (K0 J h)ᴴ = K0 J h := by
    simp only [K0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [← hRdef, hRH]
    congr 1
    simp
  have hK0N : K0 J h * (1 + Ac) = 1 - Ac := by
    simp only [K0, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [← hRdef, hRN, two_smul]; abel
  have hNK0 : (1 + Ac) * K0 J h = 1 - Ac := by
    simp only [K0, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [← hRdef, hNR, two_smul]; abel
  have hT0 : K0 J h * Z * (K0 J h)ᴴ = (1 - Ac) * Y * (1 - Ac) := by
    rw [hK0H]
    conv_lhs => rw [hZ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hK0N, Matrix.mul_assoc, Matrix.mul_assoc,
      hNK0, ← Matrix.mul_assoc]
  have hcq : (2 * cq h) * star (2 * cq h) = (h : ℂ) := by
    unfold cq
    have hs : ((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    have e1 : star (2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2)) =
        Complex.I * ((Real.sqrt h : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal]
      ring
    rw [e1]
    have e2 : 2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2) * (Complex.I * ((Real.sqrt h : ℝ) : ℂ))
        = -(Complex.I * Complex.I) * (((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ)) := by ring
    rw [e2, hs, Complex.I_mul_I]
    ring
  have hTμ : ∀ μ, Kμ J h μ * Z * (Kμ J h μ)ᴴ = (h : ℂ) • (jblock J μ * Y * (jblock J μ)ᴴ) := by
    intro μ
    simp only [Kμ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [← hRdef, hRH, mul_comm (star (2 * cq h)), ← mul_assoc, ← mul_assoc, hcq]
    simp only [hY, Matrix.mul_assoc]
  simp only [hTμ, hT0]
  rw [← Finset.smul_sum]
  conv_rhs => rw [hZ]
  have hAc2 : (h : ℂ) • ((1 / 2 : ℂ) • (A * Y + Y * A)) = (2 : ℂ) • (Ac * Y + Y * Ac) := by
    rw [hAc, smul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
    congr 1
    push_cast
    ring
  rw [smul_sub, hAc2]
  have expand : (1 + Ac) * Y * (1 + Ac) - (2 : ℂ) • (Ac * Y + Y * Ac) =
      (1 - Ac) * Y * (1 - Ac) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, two_smul]
    abel
  rw [← expand]
  abel

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- The block `(p₁, q₁)` of a reference-extended matrix. -/
def blk {r : ℕ} (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) (a b : Fin r) : Matrix σ σ ℂ :=
  Matrix.of fun i i' => W (a, i) (b, i')

lemma tildeK_mul_apply {r : ℕ} (M : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ)
    (p q : Fin r × σ) : (tildeK r M * W) p q = (M * blk W p.1 q.1) p.2 q.2 := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, k⟩ := q
  simp only [Matrix.mul_apply, tildeK, blk, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma mul_tildeK_apply {r : ℕ} (M : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ)
    (p q : Fin r × σ) : (W * tildeK r M) p q = (blk W p.1 q.1 * M) p.2 q.2 := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, k⟩ := q
  simp only [Matrix.mul_apply, tildeK, blk, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · simp

lemma sandwich_apply {r : ℕ} (M N : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ)
    (p q : Fin r × σ) :
    (tildeK r M * W * tildeK r N) p q = (M * blk W p.1 q.1 * N) p.2 q.2 := by
  rw [mul_tildeK_apply]
  have : blk (tildeK r M * W) p.1 q.1 = M * blk W p.1 q.1 := by
    ext i i'
    simp only [blk, Matrix.of_apply]
    rw [tildeK_mul_apply]
    rfl
  rw [this]

lemma tildeK_conjTranspose {r : ℕ} (M : Matrix σ σ ℂ) : (tildeK r M)ᴴ = tildeK r Mᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, tildeK, Matrix.of_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma tildeK_one {r : ℕ} : tildeK r (1 : Matrix σ σ ℂ) = 1 := by
  ext p q
  simp only [tildeK, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h]
    by_cases h2 : p.2 = q.2
    · rw [if_pos h2, if_pos (Prod.ext h h2)]
    · rw [if_neg h2, if_neg (fun e => h2 (congrArg Prod.snd e))]
  · rw [if_neg h, if_neg (fun e => h (congrArg Prod.fst e))]

lemma norm_tildeK_le {r : ℕ} (M : Matrix σ σ ℂ) : ‖tildeK r M‖ ≤ ‖M‖ := by
  refine opNorm_le_of_vn _ _ (norm_nonneg _) fun x => ?_
  have h := tildeK_norm_sq r M x
  have h0 := vn_nonneg (tildeK r M *ᵥ x)
  have h1 : 0 ≤ ‖M‖ * vn x := mul_nonneg (norm_nonneg _) (vn_nonneg _)
  rw [← mul_pow] at h
  exact (pow_le_pow_iff_left₀ h0 h1 two_ne_zero).mp h

/-- The reference extension of the dissipator. -/
noncomputable def dT (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    Matrix (Fin r × σ) (Fin r × σ) ℂ :=
  ∑ μ, tildeK r (jblock J μ) * W * tildeK r (jblock J μ)ᴴ -
    (1 / 2 : ℂ) • (tildeK r (Jᴴ * J) * W * tildeK r 1 + tildeK r 1 * W * tildeK r (Jᴴ * J))

lemma idTensor_dissJ (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (dissJ J) W = dT r J W := by
  ext p q
  simp only [idTensorSuperop, Matrix.of_apply, dissJ_apply, dT, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.add_apply, sandwich_apply, Matrix.mul_one, Matrix.one_mul]
  rfl

/-- `id_r ⊗ (Z ↦ M Z N)` is `W ↦ M̃ W Ñ`. -/
lemma idTensor_sandwich (r : ℕ) (M N : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (fun Y => M * Y * N) W = tildeK r M * W * tildeK r N := by
  ext p q
  rw [sandwich_apply]
  rfl

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section TNB
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma traceNorm_smul_le (c : ℂ) (X : Matrix ι ι ℂ) : traceNorm (c • X) ≤ ‖c‖ * traceNorm X := by
  apply traceNorm_le_of
  intro W hW
  rw [Matrix.mul_smul, ← Matrix.smul_mul]
  refine (re_trace_le _ _).trans ?_
  rw [norm_smul]
  have := traceNorm_nonneg X
  have hc := norm_nonneg c
  have h2 : ‖c‖ * ‖W‖ ≤ ‖c‖ := by nlinarith
  exact mul_le_mul_of_nonneg_right h2 this

lemma traceNorm_mul_left_le (M X : Matrix ι ι ℂ) : traceNorm (M * X) ≤ ‖M‖ * traceNorm X := by
  apply traceNorm_le_of
  intro W hW
  rw [← Matrix.mul_assoc]
  refine (re_trace_le _ _).trans ?_
  have h1 := Matrix.l2_opNorm_mul W M
  have := traceNorm_nonneg X
  have hM := norm_nonneg M
  have h2 : ‖W * M‖ ≤ ‖M‖ := h1.trans (by nlinarith [norm_nonneg W])
  exact mul_le_mul_of_nonneg_right h2 this

lemma traceNorm_mul_right_le (X M : Matrix ι ι ℂ) : traceNorm (X * M) ≤ ‖M‖ * traceNorm X := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * (X * M)).trace = ((M * W) * X).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  refine (re_trace_le _ _).trans ?_
  have h1 := Matrix.l2_opNorm_mul M W
  have := traceNorm_nonneg X
  have hM := norm_nonneg M
  have h2 : ‖M * W‖ ≤ ‖M‖ := h1.trans (by nlinarith [norm_nonneg W])
  exact mul_le_mul_of_nonneg_right h2 this

lemma traceNorm_neg (X : Matrix ι ι ℂ) : traceNorm (-X) ≤ traceNorm X := by
  have := traceNorm_smul_le (-1 : ℂ) X
  simpa using this

lemma traceNorm_sub_le (X Y : Matrix ι ι ℂ) : traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg]
  exact (traceNorm_add_le _ _).trans (add_le_add (le_refl _) (traceNorm_neg Y))

/-- Kraus-type bound with a general operator bound. -/
lemma traceNorm_kraus_gen {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (A : ν → Matrix κ ι ℂ) (α : ℝ) (hα : 0 ≤ α) (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ α ^ 2 * vn x ^ 2)
    (Z : Matrix ι ι ℂ) : traceNorm (∑ a, A a * Z * (A a)ᴴ) ≤ α ^ 2 * traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * ∑ a, A a * Z * (A a)ᴴ).trace = ((∑ a, (A a)ᴴ * W * A a) * Z).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [trace_sandwich]
  rw [e]
  refine (re_trace_le _ _).trans ?_
  have n1 := norm_sum_conj_le A A W α α hα hα hA hA
  have := traceNorm_nonneg Z
  have hW0 := norm_nonneg W
  have h2 : ‖∑ a, (A a)ᴴ * W * A a‖ ≤ α ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h2 this

end TNB

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma vn_sum_jblock (J : Matrix (Fin d × σ) σ ℂ) (y : σ → ℂ) :
    ∑ μ, vn (jblock J μ *ᵥ y) ^ 2 = vn (J *ᵥ y) ^ 2 := by
  simp only [vn_sq]
  rw [Fintype.sum_prod_type]
  rfl

lemma vn_sum_tildeK (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (x : Fin r × σ → ℂ) :
    ∑ μ, vn (tildeK r (jblock J μ) *ᵥ x) ^ 2 ≤ ‖J‖ ^ 2 * vn x ^ 2 := by
  simp only [vn_sq, tildeK_mulVec]
  have h1 : ∀ μ, ∑ p : Fin r × σ, ‖(jblock J μ *ᵥ fun j => x (p.1, j)) p.2‖ ^ 2 =
      ∑ a : Fin r, vn (jblock J μ *ᵥ fun j => x (a, j)) ^ 2 := by
    intro μ
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [vn_sq]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a : Fin r, ∑ μ, vn (jblock J μ *ᵥ fun j => x (a, j)) ^ 2 ≤
      ‖J‖ ^ 2 * vn (fun j => x (a, j)) ^ 2 := by
    intro a
    rw [vn_sum_jblock]
    have := vn_mulVec J (fun j => x (a, j))
    have h0 := vn_nonneg (J *ᵥ fun j => x (a, j))
    have h3 := pow_le_pow_left₀ h0 this 2
    rw [mul_pow] at h3
    exact h3
  calc ∑ a : Fin r, ∑ μ, vn (jblock J μ *ᵥ fun j => x (a, j)) ^ 2
      ≤ ∑ a : Fin r, ‖J‖ ^ 2 * vn (fun j => x (a, j)) ^ 2 := Finset.sum_le_sum fun a _ => h2 a
    _ = ‖J‖ ^ 2 * ∑ p : Fin r × σ, ‖x p‖ ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [vn_sq]

/-- `‖id_r ⊗ 𝒟_J‖_{1→1} ≤ 2 a_J`. -/
lemma traceNorm_dT_le (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (dT r J W) ≤ 2 * ‖Jᴴ * J‖ * traceNorm W := by
  have hJ : ‖Jᴴ * J‖ = ‖J‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose_mul_self]; ring
  have hW := traceNorm_nonneg W
  have h1 : traceNorm (∑ μ, tildeK r (jblock J μ) * W * tildeK r (jblock J μ)ᴴ) ≤
      ‖J‖ ^ 2 * traceNorm W := by
    have := traceNorm_kraus_gen (fun μ => tildeK r (jblock J μ)) ‖J‖ (norm_nonneg _)
      (vn_sum_tildeK r J) W
    simpa [tildeK_conjTranspose] using this
  have hA := norm_tildeK_le (r := r) (Jᴴ * J)
  have h2 : traceNorm (tildeK r (Jᴴ * J) * W * tildeK r 1) ≤ ‖Jᴴ * J‖ * traceNorm W := by
    rw [tildeK_one, Matrix.mul_one]
    exact (traceNorm_mul_left_le _ _).trans (mul_le_mul_of_nonneg_right hA hW)
  have h3 : traceNorm (tildeK r 1 * W * tildeK r (Jᴴ * J)) ≤ ‖Jᴴ * J‖ * traceNorm W := by
    rw [tildeK_one, Matrix.one_mul]
    exact (traceNorm_mul_right_le _ _).trans (mul_le_mul_of_nonneg_right hA hW)
  unfold dT
  refine (traceNorm_sub_le _ _).trans ?_
  have h4 := traceNorm_smul_le (1 / 2 : ℂ) (tildeK r (Jᴴ * J) * W * tildeK r 1 +
    tildeK r 1 * W * tildeK r (Jᴴ * J))
  have h5 := traceNorm_add_le (tildeK r (Jᴴ * J) * W * tildeK r 1)
    (tildeK r 1 * W * tildeK r (Jᴴ * J))
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hn] at h4
  rw [hJ] at h2 h3 ⊢
  nlinarith

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

lemma dnorm_le_of {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Superop ι ι) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ r : ℕ, ∀ Z : Matrix (Fin r × ι) (Fin r × ι) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) Φ Z) ≤ c * traceNorm Z) :
    dnorm Φ ≤ ENNReal.ofReal c := by
  unfold dnorm
  refine iSup_le (fun r => iSup_le (fun _ => iSup_le (fun Z => iSup_le (fun _ => ?_))))
  apply ENNReal.ofReal_le_ofReal
  exact div_le_of_le_mul₀ (traceNorm_nonneg Z) hc (h r Z)

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma traceNorm_S_le (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) ≤
      (h / 2 * ‖Jᴴ * J‖) * traceNorm W := by
  set R := Rm J h with hR
  have hRn : ‖R‖ ≤ 1 := norm_R_le J (h / 4) (by linarith)
  have h1R : ‖1 - R‖ ≤ h / 4 * ‖Jᴴ * J‖ := norm_one_sub_R J (h / 4) (by linarith)
  have hT1 : ‖tildeK r R - 1‖ ≤ h / 4 * ‖Jᴴ * J‖ := by
    have e : tildeK r R - 1 = tildeK r (R - 1) := by
      rw [← tildeK_one (r := r), tildeK_sub]
    rw [e]
    refine (norm_tildeK_le _).trans ?_
    rw [norm_sub_rev]; exact h1R
  have hT2 : ‖tildeK r R‖ ≤ 1 := (norm_tildeK_le _).trans hRn
  have e : tildeK r R * W * tildeK r R - W =
      (tildeK r R - 1) * (W * tildeK r R) + W * (tildeK r R - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [e]
  have hW := traceNorm_nonneg W
  have hA := norm_nonneg (Jᴴ * J)
  have a1 : traceNorm ((tildeK r R - 1) * (W * tildeK r R)) ≤ h / 4 * ‖Jᴴ * J‖ * traceNorm W := by
    refine (traceNorm_mul_left_le _ _).trans ?_
    have a2 : traceNorm (W * tildeK r R) ≤ traceNorm W := by
      refine (traceNorm_mul_right_le _ _).trans ?_
      nlinarith
    have hn := norm_nonneg (tildeK r R - 1)
    calc ‖tildeK r R - 1‖ * traceNorm (W * tildeK r R) ≤ ‖tildeK r R - 1‖ * traceNorm W :=
          mul_le_mul_of_nonneg_left a2 hn
      _ ≤ h / 4 * ‖Jᴴ * J‖ * traceNorm W := mul_le_mul_of_nonneg_right hT1 hW
  have a3 : traceNorm (W * (tildeK r R - 1)) ≤ h / 4 * ‖Jᴴ * J‖ * traceNorm W :=
    (traceNorm_mul_right_le _ _).trans (mul_le_mul_of_nonneg_right hT1 hW)
  refine (traceNorm_add_le _ _).trans ?_
  linarith

lemma idTensor_part2 (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (fun Z => reducedJ h J Z - Z - (h : ℂ) • dissJ J Z) W =
      (h : ℂ) • dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) := by
  have hpt : ∀ Y : Matrix σ σ ℂ, reducedJ h J Y - Y - (h : ℂ) • dissJ J Y =
      (h : ℂ) • dissJ J (Rm J h * Y * Rm J h - Y) := by
    intro Y
    rw [part1 J h hh, map_sub, smul_sub]
    abel
  rw [← idTensor_dissJ]
  ext p q
  have hb : (Matrix.of fun i i' =>
      (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) (p.1, i) (q.1, i')) =
      Rm J h * (Matrix.of fun i i' => W (p.1, i) (q.1, i')) * Rm J h -
        Matrix.of fun i i' => W (p.1, i) (q.1, i') := by
    ext i i'
    simp only [Matrix.sub_apply, Matrix.of_apply]
    rw [sandwich_apply]
    rfl
  simp only [idTensorSuperop, Matrix.of_apply, hpt, Matrix.smul_apply, hb]

lemma part2_bound (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (r : ℕ)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (idTensorSuperop (R := Fin r)
      (fun Z => reducedJ h J Z - Z - (h : ℂ) • dissJ J Z) W) ≤
      h ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm W := by
  rw [idTensor_part2 r J h hh]
  have hA := norm_nonneg (Jᴴ * J)
  have hW := traceNorm_nonneg W
  have b1 := traceNorm_smul_le (h : ℂ) (dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W))
  have b2 := traceNorm_dT_le r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W)
  have b3 := traceNorm_S_le r J h hh W
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh] at b1
  have b4 : 2 * ‖Jᴴ * J‖ * traceNorm (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) ≤
      2 * ‖Jᴴ * J‖ * ((h / 2 * ‖Jᴴ * J‖) * traceNorm W) :=
    mul_le_mul_of_nonneg_left b3 (by positivity)
  calc traceNorm ((h : ℂ) • dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W))
      ≤ h * traceNorm (dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W)) := b1
    _ ≤ h * (2 * ‖Jᴴ * J‖ * ((h / 2 * ‖Jᴴ * J‖) * traceNorm W)) :=
        mul_le_mul_of_nonneg_left (b2.trans b4) hh
    _ = h ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm W := by ring

/-- **Eq. (58)**. -/
theorem part2 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    dnorm (fun Z => reducedJ h J Z - Z - (h : ℂ) • dissJ J Z) ≤
      ENNReal.ofReal (h ^ 2 * ‖Jᴴ * J‖ ^ 2) :=
  dnorm_le_of _ _ (by positivity) fun r W => part2_bound J h hh r W

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator Nat

section BA
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma norm_pow_le_of (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) (n : ℕ) : ‖Y ^ n‖ ≤ ‖Y‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

lemma real_exp_eq_tsum (t : ℝ) : Real.exp t = ∑' n : ℕ, t ^ n / (n ! : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma real_exp_summable (t : ℝ) : Summable fun n : ℕ => t ^ n / (n ! : ℝ) :=
  NormedSpace.expSeries_div_summable t

lemma norm_term_le (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) (n : ℕ) :
    ‖((n ! : ℂ)⁻¹) • Y ^ n‖ ≤ ‖Y‖ ^ n / (n ! : ℝ) := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_of h1 Y n) (by positivity)

lemma norm_exp_le' (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) : ‖NormedSpace.exp Y‖ ≤ Real.exp ‖Y‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), real_exp_eq_tsum]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y)).trans ?_
  exact Summable.tsum_le_tsum (fun n => norm_term_le h1 Y n)
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y) (real_exp_summable _)

lemma norm_exp_sub_le' (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) :
    ‖NormedSpace.exp Y - 1 - Y‖ ≤ ‖Y‖ ^ 2 * Real.exp ‖Y‖ := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) Y
  have hs1 : Summable fun n : ℕ => ((n + 1)! : ℂ)⁻¹ • Y ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hs
  have e : NormedSpace.exp Y - 1 - Y = ∑' n : ℕ, (((n + 2)! : ℂ)⁻¹) • Y ^ (n + 2) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simp only
    rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    simp
  rw [e, real_exp_eq_tsum, ← tsum_mul_left]
  have hn2 : Summable fun n : ℕ => ‖(((n + 2)! : ℂ)⁻¹) • Y ^ (n + 2)‖ :=
    (summable_nat_add_iff 2).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y)
  refine (norm_tsum_le_tsum_norm hn2).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hn2 ((real_exp_summable _).mul_left _)
  refine (norm_term_le h1 Y (n + 2)).trans ?_
  have hf : (n ! : ℝ) ≤ ((n + 2)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  have hpos : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [pow_add, mul_comm (‖Y‖ ^ n), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hpos hf

end BA

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section TVsec
variable (σ : Type*) [Fintype σ] [DecidableEq σ] (r : ℕ)

/-- Reference-extended matrices, normed by the trace norm. -/
def TV : Type _ := Matrix (Fin r × σ) (Fin r × σ) ℂ

instance : AddCommGroup (TV σ r) := inferInstanceAs (AddCommGroup (Matrix (Fin r × σ) (Fin r × σ) ℂ))
instance : Module ℂ (TV σ r) := inferInstanceAs (Module ℂ (Matrix (Fin r × σ) (Fin r × σ) ℂ))
noncomputable instance : Norm (TV σ r) :=
  ⟨fun X => traceNorm (show Matrix (Fin r × σ) (Fin r × σ) ℂ from X)⟩

variable {σ r}

lemma traceNorm_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (X : Matrix ι ι ℂ) :
    traceNorm (c • X) = ‖c‖ * traceNorm X := by
  refine le_antisymm (traceNorm_smul_le c X) ?_
  by_cases hc : c = 0
  · subst hc; simp only [norm_zero, zero_mul]; exact traceNorm_nonneg _
  · have h1 := traceNorm_smul_le c⁻¹ (c • X)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h1
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have := traceNorm_nonneg (c • X)
    rw [le_inv_mul_iff₀ hcn] at h1
    exact h1

lemma traceNorm_zero' {ι : Type*} [Fintype ι] [DecidableEq ι] :
    traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  have := traceNorm_smul_eq (0 : ℂ) (0 : Matrix ι ι ℂ)
  simpa using this

variable (σ r) in
lemma tv_core : NormedSpace.Core ℂ (TV σ r) where
  norm_nonneg x := traceNorm_nonneg (show Matrix (Fin r × σ) (Fin r × σ) ℂ from x)
  norm_smul c x := traceNorm_smul_eq c (show Matrix (Fin r × σ) (Fin r × σ) ℂ from x)
  norm_triangle x y := traceNorm_add_le (show Matrix (Fin r × σ) (Fin r × σ) ℂ from x)
    (show Matrix (Fin r × σ) (Fin r × σ) ℂ from y)
  norm_eq_zero_iff x := ⟨fun h => traceNorm_eq_zero h, fun h => by
    subst h; exact traceNorm_zero'⟩

noncomputable instance : NormedAddCommGroup (TV σ r) := NormedAddCommGroup.ofCore (tv_core σ r)
noncomputable instance : NormedSpace ℂ (TV σ r) := NormedSpace.ofCore (tv_core σ r)
instance : FiniteDimensional ℂ (TV σ r) :=
  inferInstanceAs (FiniteDimensional ℂ (Matrix (Fin r × σ) (Fin r × σ) ℂ))
instance : CompleteSpace (TV σ r) := FiniteDimensional.complete ℂ _

lemma tv_norm (X : TV σ r) : ‖X‖ = traceNorm (show Matrix (Fin r × σ) (Fin r × σ) ℂ from X) := rfl

lemma idTensor_add' (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (W1 W2 : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) L (W1 + W2) =
      idTensorSuperop (R := Fin r) L W1 + idTensorSuperop (R := Fin r) L W2 := by
  ext p q
  have : (Matrix.of fun i i' => (W1 + W2) (p.1, i) (q.1, i')) =
      (Matrix.of fun i i' => W1 (p.1, i) (q.1, i')) + Matrix.of fun i i' => W2 (p.1, i) (q.1, i') := by
    ext i i'; rfl
  show L (Matrix.of fun i i' => (W1 + W2) (p.1, i) (q.1, i')) p.2 q.2 =
    L (Matrix.of fun i i' => W1 (p.1, i) (q.1, i')) p.2 q.2 +
      L (Matrix.of fun i i' => W2 (p.1, i) (q.1, i')) p.2 q.2
  rw [this, map_add]; rfl

lemma idTensor_smul' (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (c : ℂ)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) L (c • W) = c • idTensorSuperop (R := Fin r) L W := by
  ext p q
  have : (Matrix.of fun i i' => (c • W) (p.1, i) (q.1, i')) =
      c • Matrix.of fun i i' => W (p.1, i) (q.1, i') := by
    ext i i'; rfl
  show L (Matrix.of fun i i' => (c • W) (p.1, i) (q.1, i')) p.2 q.2 =
    c • L (Matrix.of fun i i' => W (p.1, i) (q.1, i')) p.2 q.2
  rw [this, map_smul]; rfl

/-- `id_r ⊗ L` as a linear map of `TV`. -/
noncomputable def idTensorLin (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) : TV σ r →ₗ[ℂ] TV σ r where
  toFun W := idTensorSuperop (R := Fin r) L W
  map_add' W1 W2 := idTensor_add' L W1 W2
  map_smul' c W := idTensor_smul' L c W

/-- `id_r ⊗ L` as a continuous linear map of `TV`. -/
noncomputable def iT (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) : TV σ r →L[ℂ] TV σ r :=
  LinearMap.toContinuousLinearMap (idTensorLin L)

lemma iT_apply (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (W : TV σ r) :
    iT (r := r) L W = idTensorSuperop (R := Fin r) L W := rfl

lemma iT_add (L1 L2 : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (L1 + L2) = iT L1 + iT L2 := by
  ext W p q
  rfl

lemma iT_smul (c : ℂ) (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (c • L) = c • iT L := by
  ext W p q
  rfl

lemma iT_mul (L1 L2 : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (L1 * L2) = iT L1 * iT L2 := by
  ext W p q
  rfl

lemma iT_one : iT (r := r) (1 : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) = 1 := by
  ext W p q
  rfl

lemma iT_pow (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (k : ℕ) : iT (r := r) (L ^ k) = iT L ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, iT_one]
  | succ k ih => rw [pow_succ, pow_succ, iT_mul, ih]

end TVsec

end A1

namespace SEX

theorem exp_summable' {n : Type*} [Fintype n] [DecidableEq n] (x : Matrix n n ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • x ^ k) := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.expSeries_summable' (𝕂 := ℂ) x

end SEX

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section ExpMap
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ}

/-- `id_r ⊗ e^{tℒ} = e^{t (id_r ⊗ ℒ)}`. -/
lemma iT_supExp (t : ℝ) (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (supExp t L) = NormedSpace.exp ((t : ℂ) • iT (r := r) L) := by
  set Φ := LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ σ σ) with hΦ
  let ψ : Matrix (σ × σ) (σ × σ) ℂ →ₗ[ℂ] (TV σ r →L[ℂ] TV σ r) :=
    { toFun := fun M => iT (Φ.symm M)
      map_add' := fun M N => by rw [map_add, iT_add]
      map_smul' := fun c M => by rw [map_smul, iT_smul]; rfl }
  have hψc : Continuous ψ := ψ.continuous_of_finiteDimensional
  let ψc : Matrix (σ × σ) (σ × σ) ℂ →L[ℂ] (TV σ r →L[ℂ] TV σ r) := ⟨ψ, hψc⟩
  have h1 : iT (r := r) (supExp t L) = ψc (NormedSpace.exp ((t : ℂ) • Φ L)) := rfl
  rw [h1, NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simp only
  rw [ψc.map_tsum (SEX.exp_summable' _)]
  congr 1
  funext k
  show ψ (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Φ L) ^ k) = _
  rw [map_smul]
  congr 1
  show iT (Φ.symm (((t : ℂ) • Φ L) ^ k)) = _
  rw [map_pow, map_smul, AlgEquiv.symm_apply_apply, iT_pow, iT_smul]

end ExpMap

section Chan
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ} {r : ℕ}

/-- The reduced Cayley channel as a linear map, via Eq. (57). -/
noncomputable def Pl (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ :=
  LinearMap.id + (h : ℂ) • (dissJ J ∘ₗ (LinearMap.mulLeft ℂ (Rm J h) ∘ₗ
    LinearMap.mulRight ℂ (Rm J h)))

lemma Pl_apply (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (Z : Matrix σ σ ℂ) :
    Pl J h Z = reducedJ h J Z := by
  rw [part1 J h hh]
  simp only [Pl, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_assoc]

lemma Pl_fun (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    (⇑(Pl J h) : Superop σ σ) = reducedJ h J := funext (Pl_apply J h hh)

/-- The Kraus family of the reduced Cayley channel. -/
noncomputable def KK (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Fin (d + 1) → Matrix σ σ ℂ :=
  Fin.cons (K0 J h) (Kμ J h)

lemma KK_zero (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : KK J h 0 = K0 J h := rfl

lemma KK_succ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (μ : Fin d) : KK J h μ.succ = Kμ J h μ := rfl

/-- Kraus normalization `K₀†K₀ + Σ_µ K_µ†K_µ = I`. -/
lemma kraus_norm (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    ∑ j : Fin (d + 1), (KK J h j)ᴴ * KK J h j = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [KK_zero, KK_succ]
  set R := Rm J h with hRdef
  have hRH : Rᴴ = R := R_herm J (h / 4)
  have hRN : R * (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) = 1 := Rm_mul J h hh
  have hcq : star (2 * cq h) * (2 * cq h) = (h : ℂ) := by
    unfold cq
    have hs : ((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    have e1 : star (2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2)) =
        Complex.I * ((Real.sqrt h : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal]
      ring
    rw [e1]
    have e2 : Complex.I * ((Real.sqrt h : ℝ) : ℂ) * (2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2))
        = -(Complex.I * Complex.I) * (((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ)) := by ring
    rw [e2, hs, Complex.I_mul_I]
    ring
  have hjump : ∑ μ, (Kμ J h μ)ᴴ * Kμ J h μ = (h : ℂ) • (R * (Jᴴ * J) * R) := by
    have e : ∀ μ, (Kμ J h μ)ᴴ * Kμ J h μ =
        (h : ℂ) • (R * ((jblock J μ)ᴴ * jblock J μ) * R) := by
      intro μ
      simp only [Kμ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [← hRdef, hRH, mul_comm, hcq]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun μ _ => e μ, ← Finset.smul_sum, ← sum_jblock, Matrix.mul_sum,
      Matrix.sum_mul]
  rw [hjump]
  have hK0 : (K0 J h)ᴴ * K0 J h = (4 : ℂ) • (R * R) - (4 : ℂ) • R + 1 := by
    simp only [K0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [← hRdef, hRH]
    have : star (2 : ℂ) = 2 := by simp
    rw [this]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    norm_num
    abel_nf
    module
  rw [hK0]
  have key : R * R + ((h / 4 : ℝ) : ℂ) • (R * (Jᴴ * J) * R) = R := by
    have e := congrArg (fun M => M * R) hRN
    rw [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
      Matrix.smul_mul] at e
    exact e
  have key4 : (4 : ℂ) • (R * R) + (h : ℂ) • (R * (Jᴴ * J) * R) = (4 : ℂ) • R := by
    have e := congrArg (fun M => (4 : ℂ) • M) key
    simp only [smul_add, smul_smul] at e
    rw [← e]
    congr 2
    push_cast
    ring
  calc (4 : ℂ) • (R * R) - (4 : ℂ) • R + 1 + (h : ℂ) • (R * (Jᴴ * J) * R)
      = ((4 : ℂ) • (R * R) + (h : ℂ) • (R * (Jᴴ * J) * R)) - (4 : ℂ) • R + 1 := by abel
    _ = 1 := by rw [key4]; abel

end Chan

end A1

namespace A1

open TN KR QAlgorithms

section Chernoff
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma tel_pow_norm (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Q : 𝔹) (hQ : ‖Q‖ ≤ 1) (k : ℕ) : ‖Q ^ k‖ ≤ 1 :=
  (norm_pow_le_of h1 Q k).trans (pow_le_one₀ (norm_nonneg _) hQ)

lemma tel_sub_one (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Q : 𝔹) (hQ : ‖Q‖ ≤ 1) (b : ℝ) (hb : ‖Q - 1‖ ≤ b) (k : ℕ) :
    ‖Q ^ k - 1‖ ≤ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Q ^ (k + 1) - 1 = Q ^ k * (Q - 1) + (Q ^ k - 1) := by
      rw [pow_succ, mul_sub, mul_one]; abel
    rw [e]
    have h2 := tel_pow_norm h1 Q hQ k
    calc ‖Q ^ k * (Q - 1) + (Q ^ k - 1)‖ ≤ ‖Q ^ k * (Q - 1)‖ + ‖Q ^ k - 1‖ := norm_add_le _ _
      _ ≤ 1 * b + k * b := by
          refine add_le_add ((norm_mul_le _ _).trans ?_) ih
          exact mul_le_mul h2 hb (norm_nonneg _) zero_le_one
      _ = ((k + 1 : ℕ) : ℝ) * b := by push_cast; ring

lemma tel_main (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Q Y : 𝔹) (hQ : ‖Q‖ ≤ 1) (x δ : ℝ) (hx : ‖Y‖ ≤ x)
    (hδ : ‖Q - 1 - Y‖ ≤ δ) (k : ℕ) :
    2 * ‖Q ^ k - 1 - (k : ℂ) • Y‖ ≤ 2 * k * δ + k * ((k : ℝ) - 1) * ((x + δ) * x) := by
  have hb : ‖Q - 1‖ ≤ x + δ := by
    have e : Q - 1 = (Q - 1 - Y) + Y := by abel
    rw [e]; refine (norm_add_le _ _).trans ?_; linarith
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hx
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Q ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℂ) • Y =
        Q ^ k * (Q - 1 - Y) + (Q ^ k - 1) * Y + (Q ^ k - 1 - (k : ℂ) • Y) := by
      push_cast
      rw [pow_succ, add_smul, one_smul]
      simp only [mul_sub, sub_mul, mul_one, one_mul]
      abel
    rw [e]
    have a1 : ‖Q ^ k * (Q - 1 - Y)‖ ≤ δ := by
      have t1 := tel_pow_norm h1 Q hQ k
      have t2 := norm_nonneg (Q - 1 - Y)
      refine (norm_mul_le _ _).trans ?_
      calc ‖Q ^ k‖ * ‖Q - 1 - Y‖ ≤ 1 * ‖Q - 1 - Y‖ := mul_le_mul_of_nonneg_right t1 t2
        _ ≤ δ := by rw [one_mul]; exact hδ
    have a2 : ‖(Q ^ k - 1) * Y‖ ≤ k * (x + δ) * x := by
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul (tel_sub_one h1 Q hQ (x + δ) hb k) hx (norm_nonneg _) (by positivity)
    have a3 := norm_add_le (Q ^ k * (Q - 1 - Y) + (Q ^ k - 1) * Y) (Q ^ k - 1 - (k : ℂ) • Y)
    have a4 := norm_add_le (Q ^ k * (Q - 1 - Y)) ((Q ^ k - 1) * Y)
    push_cast
    nlinarith

lemma tel_exp (h1 : ‖(1 : 𝔹)‖ ≤ 1) (E Q : 𝔹) (hQ : ‖Q‖ ≤ 1) (x : ℝ) (hx : 0 ≤ x)
    (hE : ∀ k : ℕ, ‖E ^ k‖ ≤ Real.exp (k * x)) (k : ℕ) :
    ‖E ^ k - Q ^ k‖ ≤ k * Real.exp (k * x) * ‖E - Q‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : E ^ (k + 1) - Q ^ (k + 1) = E ^ k * (E - Q) + (E ^ k - Q ^ k) * Q := by
      rw [pow_succ, pow_succ]; simp only [mul_sub, sub_mul]; abel
    rw [e]
    have hmono : Real.exp (k * x) ≤ Real.exp ((k + 1 : ℕ) * x) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    have b1 : ‖E ^ k * (E - Q)‖ ≤ Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hE k).trans hmono) (norm_nonneg _))
    have b2 : ‖(E ^ k - Q ^ k) * Q‖ ≤ k * Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ := by
      refine (norm_mul_le _ _).trans ?_
      have := mul_le_mul ih hQ (norm_nonneg _) (by positivity)
      refine this.trans ?_
      rw [mul_one]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
    calc ‖E ^ k * (E - Q) + (E ^ k - Q ^ k) * Q‖
        ≤ ‖E ^ k * (E - Q)‖ + ‖(E ^ k - Q ^ k) * Q‖ := norm_add_le _ _
      _ ≤ Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ + k * Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ :=
          add_le_add b1 b2
      _ = ((k + 1 : ℕ) : ℝ) * Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ := by push_cast; ring

end Chernoff

end A1

namespace A1

open TN KR QAlgorithms

lemma real_ineq (a h N : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hN : 1 ≤ N) :
    N * Real.exp (N * (h / N * (2 * a))) * ((h / N * (2 * a)) ^ 2 * Real.exp (h / N * (2 * a)) +
        (h / N) ^ 2 * a ^ 2) +
      (2 * N * ((h / N) ^ 2 * a ^ 2) + N * (N - 1) * ((h / N * (2 * a) + (h / N) ^ 2 * a ^ 2) *
        (h / N * (2 * a)))) / 2 ≤
    2 * h ^ 2 * a ^ 2 + (Real.exp (2 * (a * h)) * (4 * (a * h) ^ 2 * Real.exp (2 * (a * h)) +
      (a * h) ^ 2) + (a * h) ^ 2 + (a * h) ^ 3) / N := by
  have hN0 : 0 < N := by linarith
  set u := a * h with hu
  have hu0 : 0 ≤ u := mul_nonneg ha hh
  have hx : h / N * (2 * a) = 2 * u / N := by rw [hu]; field_simp
  have hδ : (h / N) ^ 2 * a ^ 2 = u ^ 2 / N ^ 2 := by rw [hu]; field_simp
  have hNx : N * (2 * u / N) = 2 * u := by field_simp
  rw [hx, hδ, hNx]
  have hex : Real.exp (2 * u / N) ≤ Real.exp (2 * u) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hN0]; nlinarith
  have hE0 := Real.exp_pos (2 * u)
  have hE1 := Real.exp_pos (2 * u / N)
  -- first term
  have t1 : N * Real.exp (2 * u) * ((2 * u / N) ^ 2 * Real.exp (2 * u / N) + u ^ 2 / N ^ 2) =
      Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u / N) + u ^ 2) / N := by
    field_simp
    ring
  have t1' : Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u / N) + u ^ 2) / N ≤
      Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u) + u ^ 2) / N := by
    apply div_le_div_of_nonneg_right _ hN0.le
    apply mul_le_mul_of_nonneg_left _ hE0.le
    nlinarith [sq_nonneg u]
  -- second term
  have t2 : (2 * N * (u ^ 2 / N ^ 2) + N * (N - 1) * ((2 * u / N + u ^ 2 / N ^ 2) * (2 * u / N))) / 2
      = u ^ 2 / N + (N - 1) * (2 * u * N + u ^ 2) * u / N ^ 2 := by
    field_simp
  have t2' : (N - 1) * (2 * u * N + u ^ 2) * u / N ^ 2 ≤ 2 * u ^ 2 + u ^ 3 / N := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * u ^ 2 + u ^ 3 / N = (2 * u ^ 2 * N + u ^ 3) / N := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hN0]
    nlinarith [mul_nonneg hu0 (sq_nonneg u), mul_nonneg (mul_nonneg hu0 hu0) hN0.le,
      mul_nonneg (pow_nonneg hu0 3) hN0.le, mul_nonneg (mul_nonneg hu0 (sq_nonneg u)) hN0.le,
      mul_nonneg (mul_nonneg (sq_nonneg u) hN0.le) hN0.le]
  have hsq : 2 * h ^ 2 * a ^ 2 = 2 * u ^ 2 := by rw [hu]; ring
  rw [t1, t2, hsq]
  have : (Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u) + u ^ 2) + u ^ 2 + u ^ 3) / N =
      Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u) + u ^ 2) / N + u ^ 2 / N + u ^ 3 / N := by
    field_simp
  rw [this]
  linarith

end A1

namespace A1

open TN KR QAlgorithms

/-- The constant of the `O(1/n)` remainder. -/
noncomputable def Cc (a h : ℝ) : ℝ :=
  Real.exp (2 * (a * h)) * (4 * (a * h) ^ 2 * Real.exp (2 * (a * h)) + (a * h) ^ 2) +
    (a * h) ^ 2 + (a * h) ^ 3

lemma Cc_nonneg (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) : 0 ≤ Cc a h := by
  unfold Cc
  have := mul_nonneg ha hh
  positivity

section Ch2
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma exp_nsmul' (Y : 𝔹) (k : ℕ) : NormedSpace.exp (k • Y) = NormedSpace.exp Y ^ k := by
  have hr : ∀ z : 𝔹, z ∈ Metric.eball (0 : 𝔹) (NormedSpace.expSeries ℂ 𝔹).radius := by
    intro z
    rw [NormedSpace.expSeries_radius_eq_top]
    simp
  induction k with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    rw [succ_nsmul, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
      ((Commute.refl Y).smul_left k) (hr _) (hr _), ih, pow_succ]

lemma chernoff_n (h1 : ‖(1 : 𝔹)‖ ≤ 1) (X : 𝔹) (P : ℝ → 𝔹) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hX : ‖X‖ ≤ 2 * a) (hP1 : ∀ ε, 0 ≤ ε → ‖P ε‖ ≤ 1)
    (hP2 : ∀ ε, 0 ≤ ε → ‖P ε - 1 - (ε : ℂ) • X‖ ≤ ε ^ 2 * a ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    ‖NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X‖ ≤ 2 * h ^ 2 * a ^ 2 + Cc a h / n := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  set ε : ℝ := h / n with hεdef
  have hε : 0 ≤ ε := div_nonneg hh hN0.le
  set Q := P ε with hQdef
  set Y : 𝔹 := (ε : ℂ) • X with hYdef
  set E := NormedSpace.exp Y with hEdef
  set x : ℝ := h / n * (2 * a) with hxdef
  set δ : ℝ := (h / n) ^ 2 * a ^ 2 with hδdef
  have hx0 : 0 ≤ x := by positivity
  have hY : ‖Y‖ ≤ x := by
    rw [hYdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hX hε
  have hQ1 : ‖Q‖ ≤ 1 := hP1 ε hε
  have hQ2 : ‖Q - 1 - Y‖ ≤ δ := hP2 ε hε
  have hEk : ∀ k : ℕ, ‖E ^ k‖ ≤ Real.exp (k * x) := by
    intro k
    refine (norm_pow_le_of h1 E k).trans ?_
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_exp_le' h1 Y).trans (Real.exp_le_exp.mpr hY)
  have hEQ : ‖E - Q‖ ≤ x ^ 2 * Real.exp x + δ := by
    have e : E - Q = (E - 1 - Y) - (Q - 1 - Y) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hQ2)
    refine (norm_exp_sub_le' h1 Y).trans ?_
    have hY0 := norm_nonneg Y
    exact mul_le_mul (pow_le_pow_left₀ hY0 hY 2) (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le
      (sq_nonneg x)
  have hnY : (h : ℂ) • X = (n : ℂ) • Y := by
    rw [hYdef, smul_smul]
    congr 1
    rw [hεdef]
    push_cast
    field_simp
  have hexp : NormedSpace.exp ((h : ℂ) • X) = E ^ n := by
    rw [hnY, Nat.cast_smul_eq_nsmul ℂ, exp_nsmul']
  have hsplit : NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X =
      (E ^ n - Q ^ n) + (Q ^ n - 1 - (n : ℂ) • Y) := by
    rw [hexp, hnY]; abel
  rw [hsplit]
  have b1 := tel_exp h1 E Q hQ1 x hx0 hEk n
  have b2 := tel_main h1 Q Y hQ1 x δ hY hQ2 n
  have b3 : ‖E ^ n - Q ^ n‖ ≤ n * Real.exp (n * x) * (x ^ 2 * Real.exp x + δ) :=
    b1.trans (mul_le_mul_of_nonneg_left hEQ (by positivity))
  have hreal := real_ineq a h n ha hh hN
  have hC : Cc a h = Real.exp (2 * (a * h)) * (4 * (a * h) ^ 2 * Real.exp (2 * (a * h)) +
      (a * h) ^ 2) + (a * h) ^ 2 + (a * h) ^ 3 := rfl
  rw [hC]
  calc ‖E ^ n - Q ^ n + (Q ^ n - 1 - (n : ℂ) • Y)‖
      ≤ ‖E ^ n - Q ^ n‖ + ‖Q ^ n - 1 - (n : ℂ) • Y‖ := norm_add_le _ _
    _ ≤ n * Real.exp (n * x) * (x ^ 2 * Real.exp x + δ) +
        (2 * n * δ + n * ((n : ℝ) - 1) * ((x + δ) * x)) / 2 := by linarith
    _ ≤ _ := hreal

lemma chernoff (h1 : ‖(1 : 𝔹)‖ ≤ 1) (X : 𝔹) (P : ℝ → 𝔹) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hX : ‖X‖ ≤ 2 * a) (hP1 : ∀ ε, 0 ≤ ε → ‖P ε‖ ≤ 1)
    (hP2 : ∀ ε, 0 ≤ ε → ‖P ε - 1 - (ε : ℂ) • X‖ ≤ ε ^ 2 * a ^ 2) :
    ‖NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X‖ ≤ 2 * h ^ 2 * a ^ 2 := by
  by_contra hcon
  push_neg at hcon
  set v := ‖NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X‖ with hv
  have hgap : 0 < v - 2 * h ^ 2 * a ^ 2 := by linarith
  have hC0 := Cc_nonneg a h ha hh
  obtain ⟨n, hn⟩ := exists_nat_gt (Cc a h / (v - 2 * h ^ 2 * a ^ 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hC0 hgap.le) hn
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hn0; simp at hn0
    · exact h0
  have hb := chernoff_n h1 X P a h ha hh hX hP1 hP2 n hn1
  have hlt : Cc a h / n < v - 2 * h ^ 2 * a ^ 2 := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hgap] at hn
    linarith
  linarith

end Ch2

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section Part3
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma reducedJ_kraus (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    reducedJ h J = krausApply (KK J h) := by
  funext Z
  rw [reducedJ_eq J h hh]
  simp only [krausApply, Fin.sum_univ_succ, KK_zero, KK_succ]

lemma idTensor_combo (r : ℕ) (f g : Superop σ σ) (c : ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (fun Z => f Z - Z - c • g Z) W =
      idTensorSuperop (R := Fin r) f W - W - c • idTensorSuperop (R := Fin r) g W := by
  ext p q
  rfl

lemma norm_iT_D (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) :
    ‖iT (r := r) (dissJ J)‖ ≤ 2 * ‖Jᴴ * J‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  have key : ∀ M : Matrix (Fin r × σ) (Fin r × σ) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (dissJ J) M) ≤ 2 * ‖Jᴴ * J‖ * traceNorm M := by
    intro M
    rw [idTensor_dissJ]
    exact traceNorm_dT_le r J M
  exact key W

lemma norm_iT_P (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    ‖iT (r := r) (Pl J ε)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun W => ?_
  have key : ∀ M : Matrix (Fin r × σ) (Fin r × σ) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(Pl J ε)) M) ≤ 1 * traceNorm M := by
    intro M
    rw [Pl_fun J ε hε, reducedJ_kraus J ε hε, idTensor_kraus, one_mul]
    exact traceNorm_kraus_le (fun j => tildeK r (KK J ε j))
      (tildeK_sq r (KK J ε) (kraus_norm J ε hε)) M
  exact key W

lemma norm_iT_P_sub (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    ‖iT (r := r) (Pl J ε) - 1 - (ε : ℂ) • iT (r := r) (dissJ J)‖ ≤ ε ^ 2 * ‖Jᴴ * J‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  have key : ∀ M : Matrix (Fin r × σ) (Fin r × σ) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(Pl J ε)) M - M -
        (ε : ℂ) • idTensorSuperop (R := Fin r) (dissJ J) M) ≤
        ε ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm M := by
    intro M
    rw [← idTensor_combo, Pl_fun J ε hε]
    exact part2_bound J ε hε r M
  exact key W

/-- The trace-norm bound behind Eq. (59), for a fixed reference dimension. -/
lemma part3_bound (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (r : ℕ)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (idTensorSuperop (R := Fin r)
      (fun Z => supExp h (dissJ J) Z - Z - (h : ℂ) • dissJ J Z) W) ≤
      2 * h ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm W := by
  have h1 : ‖(1 : TV σ r →L[ℂ] TV σ r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hc := chernoff h1 (iT (r := r) (dissJ J)) (fun ε => iT (r := r) (Pl J ε)) ‖Jᴴ * J‖ h
    (norm_nonneg _) hh (norm_iT_D r J) (fun ε hε => norm_iT_P r J ε hε)
    (fun ε hε => norm_iT_P_sub r J ε hε)
  rw [← iT_supExp] at hc
  have key : ∀ V : TV σ r,
      ‖(iT (r := r) (supExp h (dissJ J)) - 1 - (h : ℂ) • iT (r := r) (dissJ J)) V‖ ≤
        2 * h ^ 2 * ‖Jᴴ * J‖ ^ 2 * ‖V‖ := fun V =>
    (ContinuousLinearMap.le_opNorm _ V).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [idTensor_combo]
  exact key W

/-- **Eq. (59)**. -/
theorem part3 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    dnorm (fun Z => supExp h (dissJ J) Z - Z - (h : ℂ) • dissJ J Z) ≤
      ENNReal.ofReal (2 * h ^ 2 * ‖Jᴴ * J‖ ^ 2) :=
  dnorm_le_of _ _ (by positivity) fun r W => part3_bound J h hh r W

end Part3

end A1
namespace SE

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem exp_summable (x : Matrix n n ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • x ^ k) := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.expSeries_summable' (𝕂 := ℂ) x

theorem map_exp_of_pow (ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (x : Matrix n n ℂ)
    (hψ : ∀ k : ℕ, ψ (x ^ k) = ψ x ^ k) : ψ (NormedSpace.exp x) = NormedSpace.exp (ψ x) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hc : Continuous ψ := ψ.continuous_of_finiteDimensional
  let ψc : Matrix n n ℂ →L[ℂ] Matrix m m ℂ := ⟨ψ, hc⟩
  show ψc (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • x ^ k) = _
  rw [ψc.map_tsum (exp_summable x)]
  congr 1
  funext k
  show ψ (((k.factorial : ℂ)⁻¹) • x ^ k) = _
  rw [map_smul, hψ]

end SE

namespace SE2

open LindbladShallow

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem supExp_ham (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) (Z : Matrix n n ℂ) :
    supExp t (hamSup H) Z = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * Z *
      (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H))ᴴ := by
  set Φ := LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ n n) with hΦ
  set c1 : ℂ := -(Complex.I * (t : ℂ))
  set c2 : ℂ := Complex.I * (t : ℂ)
  have hEnd : (t : ℂ) • hamSup H = LinearMap.mulLeft ℂ (c1 • H) + LinearMap.mulRight ℂ (c2 • H) := by
    ext1 Y
    simp only [hamSup, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, smul_sub, smul_smul, c1, c2,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring
  have hL : (t : ℂ) • Φ (hamSup H) = Φ (LinearMap.mulLeft ℂ (c1 • H)) + Φ (LinearMap.mulRight ℂ (c2 • H)) := by
    rw [← map_smul, hEnd, map_add]
  have hcomm : Commute (Φ (LinearMap.mulLeft ℂ (c1 • H))) (Φ (LinearMap.mulRight ℂ (c2 • H))) :=
    (LinearMap.commute_mulLeft_right (c1 • H) (c2 • H)).map Φ
  let ψL : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ := Φ.toLinearMap ∘ₗ LinearMap.mul ℂ (Matrix n n ℂ)
  let ψR : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ := Φ.toLinearMap ∘ₗ (LinearMap.mul ℂ (Matrix n n ℂ)).flip
  have hψL : ∀ x : Matrix n n ℂ, ψL x = Φ (LinearMap.mulLeft ℂ x) := fun x => rfl
  have hψR : ∀ x : Matrix n n ℂ, ψR x = Φ (LinearMap.mulRight ℂ x) := fun x => rfl
  have eL : NormedSpace.exp (Φ (LinearMap.mulLeft ℂ (c1 • H))) =
      Φ (LinearMap.mulLeft ℂ (NormedSpace.exp (c1 • H))) := by
    rw [← hψL, ← hψL]
    symm
    apply SE.map_exp_of_pow
    intro k
    rw [hψL, hψL, ← LinearMap.pow_mulLeft, map_pow]
  have eR : NormedSpace.exp (Φ (LinearMap.mulRight ℂ (c2 • H))) =
      Φ (LinearMap.mulRight ℂ (NormedSpace.exp (c2 • H))) := by
    rw [← hψR, ← hψR]
    symm
    apply SE.map_exp_of_pow
    intro k
    rw [hψR, hψR, ← LinearMap.pow_mulRight, map_pow]
  have hstar : (NormedSpace.exp (c1 • H))ᴴ = NormedSpace.exp (c2 • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 2
    simp [c1, c2, Complex.conj_ofReal]
  unfold supExp
  rw [← hΦ, hL, Matrix.exp_add_of_commute _ _ hcomm, eL, eR, ← map_mul, AlgEquiv.symm_apply_apply,
    hstar]
  simp [Matrix.mul_assoc]

end SE2

namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

section Stack
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Stack a list of jump operators into one stacked jump map. -/
def stackJ (Ls : List (Matrix n n ℂ)) : Matrix (Fin Ls.length × n) n ℂ :=
  Matrix.of fun p j => (Ls.get p.1) p.2 j

lemma jblock_stack (Ls : List (Matrix n n ℂ)) (μ : Fin Ls.length) :
    jblock (stackJ Ls) μ = Ls.get μ := by
  ext i j; rfl

lemma dissJ_stack (Ls : List (Matrix n n ℂ)) : dissJ (stackJ Ls) = (Ls.map jumpSup).sum := by
  unfold dissJ
  simp only [jblock_stack]
  rw [← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get Ls]
  rw [List.map_ofFn]
  rfl

lemma gksl_eq (H : Matrix n n ℂ) (Ls : List (Matrix n n ℂ)) :
    gksl H Ls = hamSup H + dissJ (stackJ Ls) := by
  rw [dissJ_stack]; rfl

/-- The exponential of a skew-Hermitian matrix is unitary. -/
lemma exp_star_mul (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) *
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) = 1 := by
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  have hc : star (-(Complex.I * (t : ℂ))) = -(-(Complex.I * (t : ℂ))) := by
    simp [Complex.conj_ofReal]
  have hcomm : Commute (-((-(Complex.I * (t : ℂ))) • H)) ((-(Complex.I * (t : ℂ))) • H) :=
    (Commute.refl _).neg_left
  rw [hc, neg_smul, ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]

lemma norm_iT_ham (r : ℕ) (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    ‖iT (r := r) (supExp t (hamSup H))‖ ≤ 1 := by
  set U := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) with hU
  have hUU : star U * U = 1 := exp_star_mul H hH t
  have hUn : ‖U‖ ≤ 1 := norm_unitary_le U hUU
  have hUHn : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun W => ?_
  have key : ∀ M : Matrix (Fin r × n) (Fin r × n) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(supExp t (hamSup H))) M) ≤ 1 * traceNorm M := by
    intro M
    have hf : (⇑(supExp t (hamSup H)) : Superop n n) = fun Z => U * Z * Uᴴ := by
      funext Z
      exact SE2.supExp_ham H hH t Z
    rw [hf, idTensor_sandwich, one_mul]
    have hM := traceNorm_nonneg M
    have a1 := traceNorm_mul_left_le (tildeK r U) (M * tildeK r Uᴴ)
    have a2 := traceNorm_mul_right_le M (tildeK r Uᴴ)
    have b1 : ‖tildeK r U‖ ≤ 1 := (norm_tildeK_le U).trans hUn
    have b2 : ‖tildeK r Uᴴ‖ ≤ 1 := (norm_tildeK_le Uᴴ).trans hUHn
    rw [Matrix.mul_assoc]
    calc traceNorm (tildeK r U * (M * tildeK r Uᴴ)) ≤ ‖tildeK r U‖ * traceNorm (M * tildeK r Uᴴ) := a1
      _ ≤ 1 * (1 * traceNorm M) := by
          apply mul_le_mul b1 (a2.trans (mul_le_mul_of_nonneg_right b2 hM))
            (traceNorm_nonneg _) zero_le_one
      _ = traceNorm M := by ring
  exact key W

end Stack

end A3

namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

lemma real_ineq2 (t X K N : ℝ) (ht : 0 ≤ t) (hX : 0 ≤ X) (hK : 0 ≤ K) (hN : 1 ≤ N) :
    N * Real.exp (N * (t / N * X)) * ((t / N * X) ^ 2 * Real.exp (t / N * X) + K * (t / N) ^ 2) ≤
      t ^ 2 * Real.exp (t * X) * (X ^ 2 * Real.exp (t * X) + K) / N := by
  have hN0 : 0 < N := by linarith
  have hNx : N * (t / N * X) = t * X := by field_simp
  rw [hNx]
  have hex : Real.exp (t / N * X) ≤ Real.exp (t * X) := by
    apply Real.exp_le_exp.mpr
    have : t / N ≤ t := div_le_self ht hN
    nlinarith
  have e : N * Real.exp (t * X) * ((t / N * X) ^ 2 * Real.exp (t / N * X) + K * (t / N) ^ 2) =
      t ^ 2 * Real.exp (t * X) * (X ^ 2 * Real.exp (t / N * X) + K) / N := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ hN0.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg X]

section Contr
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

/-- A semigroup approximated to second order by contractions is contractive. -/
lemma contraction_of_approx (h1 : ‖(1 : 𝔹)‖ ≤ 1) (X : 𝔹) (P : ℝ → 𝔹) (K : ℝ) (hK : 0 ≤ K)
    (hP1 : ∀ ε, 0 ≤ ε → ε ≤ 1 → ‖P ε‖ ≤ 1)
    (hP2 : ∀ ε, 0 ≤ ε → ε ≤ 1 → ‖P ε - 1 - (ε : ℂ) • X‖ ≤ K * ε ^ 2) (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • X)‖ ≤ 1 := by
  set C := t ^ 2 * Real.exp (t * ‖X‖) * (‖X‖ ^ 2 * Real.exp (t * ‖X‖) + K) with hCdef
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ n : ℕ, 1 ≤ n → t ≤ n → ‖NormedSpace.exp ((t : ℂ) • X)‖ ≤ 1 + C / n := by
    intro n hn htn
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hN0 : (0 : ℝ) < n := by linarith
    set ε : ℝ := t / n with hεdef
    have hε0 : 0 ≤ ε := div_nonneg ht hN0.le
    have hε1 : ε ≤ 1 := (div_le_one hN0).mpr htn
    set Q := P ε with hQdef
    set Y : 𝔹 := (ε : ℂ) • X with hYdef
    set E := NormedSpace.exp Y with hEdef
    set x : ℝ := t / n * ‖X‖ with hxdef
    have hx0 : 0 ≤ x := by positivity
    have hY : ‖Y‖ ≤ x := by
      rw [hYdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
    have hQ1 : ‖Q‖ ≤ 1 := hP1 ε hε0 hε1
    have hEk : ∀ k : ℕ, ‖E ^ k‖ ≤ Real.exp (k * x) := by
      intro k
      refine (norm_pow_le_of h1 E k).trans ?_
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_exp_le' h1 Y).trans (Real.exp_le_exp.mpr hY)
    have hEQ : ‖E - Q‖ ≤ x ^ 2 * Real.exp x + K * ε ^ 2 := by
      have e : E - Q = (E - 1 - Y) - (Q - 1 - Y) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hP2 ε hε0 hε1))
      refine (norm_exp_sub_le' h1 Y).trans ?_
      have hY0 := norm_nonneg Y
      exact mul_le_mul (pow_le_pow_left₀ hY0 hY 2) (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le
        (sq_nonneg x)
    have hnY : (t : ℂ) • X = (n : ℂ) • Y := by
      rw [hYdef, smul_smul]
      congr 1
      rw [hεdef]
      push_cast
      field_simp
    have hexp : NormedSpace.exp ((t : ℂ) • X) = E ^ n := by
      rw [hnY, Nat.cast_smul_eq_nsmul ℂ, exp_nsmul']
    rw [hexp]
    have b1 := tel_exp h1 E Q hQ1 x hx0 hEk n
    have b2 := tel_pow_norm h1 Q hQ1 n
    have b3 : ‖E ^ n - Q ^ n‖ ≤ n * Real.exp (n * x) * (x ^ 2 * Real.exp x + K * ε ^ 2) :=
      b1.trans (mul_le_mul_of_nonneg_left hEQ (by positivity))
    have b4 := real_ineq2 t ‖X‖ K n ht (norm_nonneg _) hK hN
    have e : E ^ n = Q ^ n + (E ^ n - Q ^ n) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : n * Real.exp (n * x) * (x ^ 2 * Real.exp x + K * ε ^ 2) ≤ C / n := b4
    linarith
  by_contra hcon
  push_neg at hcon
  set v := ‖NormedSpace.exp ((t : ℂ) • X)‖ with hv
  have hgap : 0 < v - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max 1 t) (C / (v - 1)))
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_left _ _) ((le_max_left _ _).trans hn.le)
  have hnt : t ≤ n := le_trans (le_max_right _ _) ((le_max_left _ _).trans hn.le)
  have hnC : C / (v - 1) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb := hbound n (by exact_mod_cast hn1) hnt
  have hlt : C / n < v - 1 := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hgap] at hnC
    linarith
  linarith

end Contr

lemma comb_ineq (ε A B a e1 e2 e3 e4 v : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (c1 : e1 ≤ ε ^ 2 * (A ^ 2 * Real.exp A)) (c2 : e2 ≤ (ε * A) * (ε ^ 2 * a ^ 2))
    (c3 : e3 ≤ (ε * A) * (ε * B)) (c4 : e4 ≤ ε ^ 2 * a ^ 2) (hv : v ≤ e1 + e2 + e3 + e4) :
    v ≤ (A ^ 2 * Real.exp A + A * a ^ 2 + A * B + a ^ 2) * ε ^ 2 := by
  have h3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  have h2 : (ε * A) * (ε ^ 2 * a ^ 2) ≤ ε ^ 2 * (A * a ^ 2) := by
    have : (ε * A) * (ε ^ 2 * a ^ 2) = ε ^ 3 * (A * a ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg hA (sq_nonneg a))
  have e3' : (ε * A) * (ε * B) = ε ^ 2 * (A * B) := by ring
  nlinarith

section GC
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Positive-time contractivity** of a GKSL semigroup (reference-extended trace norm). -/
lemma gksl_contr (r : ℕ) (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hL : IsGKSL L) (t : ℝ)
    (ht : 0 ≤ t) : ‖NormedSpace.exp ((t : ℂ) • iT (r := r) L)‖ ≤ 1 := by
  obtain ⟨H, hH, Ls, rfl⟩ := hL
  rw [gksl_eq]
  set J := stackJ Ls with hJ
  set XH := iT (r := r) (hamSup H) with hXH
  set XD := iT (r := r) (dissJ J) with hXD
  have hX : iT (r := r) (hamSup H + dissJ J) = XH + XD := iT_add _ _
  rw [hX]
  set a := ‖Jᴴ * J‖ with ha
  have h1 : ‖(1 : TV n r →L[ℂ] TV n r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine contraction_of_approx h1 (XH + XD)
    (fun ε => iT (r := r) (supExp ε (hamSup H)) * iT (r := r) (Pl J ε))
    (‖XH‖ ^ 2 * Real.exp ‖XH‖ + ‖XH‖ * a ^ 2 + ‖XH‖ * ‖XD‖ + a ^ 2) (by positivity) ?_ ?_ t ht
  · intro ε hε0 _
    calc ‖iT (r := r) (supExp ε (hamSup H)) * iT (r := r) (Pl J ε)‖
        ≤ ‖iT (r := r) (supExp ε (hamSup H))‖ * ‖iT (r := r) (Pl J ε)‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_iT_ham r H hH ε) (norm_iT_P r J ε hε0) (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  · intro ε hε0 hε1
    set EH := iT (r := r) (supExp ε (hamSup H)) with hEHdef
    have hEH : EH = NormedSpace.exp ((ε : ℂ) • XH) := iT_supExp ε (hamSup H)
    set Φ := iT (r := r) (Pl J ε) with hΦdef
    have hΦ1 : ‖Φ‖ ≤ 1 := norm_iT_P r J ε hε0
    have hΦ2 : ‖Φ - 1 - (ε : ℂ) • XD‖ ≤ ε ^ 2 * a ^ 2 := norm_iT_P_sub r J ε hε0
    set Y1 : TV n r →L[ℂ] TV n r := (ε : ℂ) • XH with hY1
    set Y2 : TV n r →L[ℂ] TV n r := (ε : ℂ) • XD with hY2
    have hY1n : ‖Y1‖ = ε * ‖XH‖ := by
      rw [hY1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
    have hY2n : ‖Y2‖ = ε * ‖XD‖ := by
      rw [hY2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
    have hE2 : ‖EH - 1 - Y1‖ ≤ ‖Y1‖ ^ 2 * Real.exp ‖Y1‖ := by
      rw [hEH]; exact norm_exp_sub_le' h1 _
    have e : EH * Φ - 1 - (ε : ℂ) • (XH + XD) =
        (EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2) + Y1 * Y2 + (Φ - 1 - Y2) := by
      rw [smul_add, ← hY1, ← hY2]
      noncomm_ring
    rw [e]
    have hXH0 := norm_nonneg XH
    have hXD0 := norm_nonneg XD
    have c1 : ‖(EH - 1 - Y1) * Φ‖ ≤ ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖) := by
      refine (norm_mul_le _ _).trans ?_
      have : ‖EH - 1 - Y1‖ ≤ ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖) := by
        refine hE2.trans ?_
        rw [hY1n]
        have hexp : Real.exp (ε * ‖XH‖) ≤ Real.exp ‖XH‖ := by
          apply Real.exp_le_exp.mpr; nlinarith
        calc (ε * ‖XH‖) ^ 2 * Real.exp (ε * ‖XH‖) ≤ (ε * ‖XH‖) ^ 2 * Real.exp ‖XH‖ :=
              mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
          _ = ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖) := by ring
      calc ‖EH - 1 - Y1‖ * ‖Φ‖ ≤ (ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖)) * 1 :=
            mul_le_mul this hΦ1 (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    have c2 : ‖Y1 * (Φ - 1 - Y2)‖ ≤ (ε * ‖XH‖) * (ε ^ 2 * a ^ 2) := by
      refine (norm_mul_le _ _).trans ?_
      rw [hY1n]
      exact mul_le_mul_of_nonneg_left hΦ2 (mul_nonneg hε0 hXH0)
    have c3 : ‖Y1 * Y2‖ ≤ (ε * ‖XH‖) * (ε * ‖XD‖) := by
      refine (norm_mul_le _ _).trans ?_
      rw [hY1n, hY2n]
    have c4 : ‖Φ - 1 - Y2‖ ≤ ε ^ 2 * a ^ 2 := hΦ2
    have tot : ‖(EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2) + Y1 * Y2 + (Φ - 1 - Y2)‖ ≤
        ‖(EH - 1 - Y1) * Φ‖ + ‖Y1 * (Φ - 1 - Y2)‖ + ‖Y1 * Y2‖ + ‖Φ - 1 - Y2‖ := by
      have t1 := norm_add_le ((EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2) + Y1 * Y2) (Φ - 1 - Y2)
      have t2 := norm_add_le ((EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2)) (Y1 * Y2)
      have t3 := norm_add_le ((EH - 1 - Y1) * Φ) (Y1 * (Φ - 1 - Y2))
      linarith
    exact comb_ineq ε ‖XH‖ ‖XD‖ a _ _ _ _ _ hε0 hε1 hXH0 hXD0 c1 c2 c3 c4 tot
end GC

end A3

namespace A3

open TN KR QAlgorithms A1

section TwoTerm
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma hasDerivAt_expR (Y : 𝔹) (u : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp ((v : ℂ) • Y)) (NormedSpace.exp ((u : ℂ) • Y) * Y) u := by
  have := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y u
  simpa only [Complex.coe_smul] using this

lemma hasDerivAt_expR' (Y : 𝔹) (u : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp ((v : ℂ) • Y)) (Y * NormedSpace.exp ((u : ℂ) • Y)) u := by
  have := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y u
  simpa only [Complex.coe_smul] using this

lemma hasDerivAt_expR_rev (Y : 𝔹) (s u : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp (((s - v : ℝ) : ℂ) • Y))
      (-(Y * NormedSpace.exp (((s - u : ℝ) : ℂ) • Y))) u := by
  have h1 := hasDerivAt_expR' Y (s - u)
  have h2 : HasDerivAt (fun v : ℝ => s - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub s
  have h3 := h1.scomp u h2
  have e : (-1 : ℝ) • (Y * NormedSpace.exp (((s - u : ℝ) : ℂ) • Y)) =
      -(Y * NormedSpace.exp (((s - u : ℝ) : ℂ) • Y)) := neg_one_smul ℝ _
  rw [e] at h3
  exact h3

lemma comm_exp_bound (X Y : 𝔹) (hY : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • Y)‖ ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X‖ ≤
      s * ‖X * Y - Y * X‖ := by
  set f : ℝ → 𝔹 := fun u => NormedSpace.exp ((u : ℂ) • Y) * X *
    NormedSpace.exp (((s - u : ℝ) : ℂ) • Y) with hf
  set f' : ℝ → 𝔹 := fun u => NormedSpace.exp ((u : ℂ) • Y) * (Y * X - X * Y) *
    NormedSpace.exp (((s - u : ℝ) : ℂ) • Y) with hf'
  have hd : ∀ u, HasDerivAt f (f' u) u := by
    intro u
    have h1 := ((hasDerivAt_expR Y u).mul_const X).mul (hasDerivAt_expR_rev Y s u)
    convert h1 using 1
    · rfl
    · rw [hf']
      beta_reduce
      noncomm_ring
  have hbound : ∀ u ∈ Set.Ico (0 : ℝ) s, ‖f' u‖ ≤ ‖X * Y - Y * X‖ := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hsu : 0 ≤ s - u := by linarith [hu.2]
    have a1 := hY u hu0
    have a2 := hY (s - u) hsu
    simp only [hf']
    refine (norm_mul_le _ _).trans ?_
    have a3 : ‖NormedSpace.exp ((u : ℂ) • Y) * (Y * X - X * Y)‖ ≤ ‖X * Y - Y * X‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_sub_rev (Y * X)]
      calc ‖NormedSpace.exp ((u : ℂ) • Y)‖ * ‖X * Y - Y * X‖ ≤ 1 * ‖X * Y - Y * X‖ :=
            mul_le_mul_of_nonneg_right a1 (norm_nonneg _)
        _ = _ := one_mul _
    calc ‖NormedSpace.exp ((u : ℂ) • Y) * (Y * X - X * Y)‖ *
          ‖NormedSpace.exp (((s - u : ℝ) : ℂ) • Y)‖ ≤ ‖X * Y - Y * X‖ * 1 :=
          mul_le_mul a3 a2 (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_one _
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f')
    (C := ‖X * Y - Y * X‖) (a := 0) (b := s) (fun u _ => (hd u).hasDerivWithinAt) hbound s
    ⟨hs, le_refl s⟩
  have e1 : f s = NormedSpace.exp ((s : ℂ) • Y) * X := by
    show NormedSpace.exp ((s : ℂ) • Y) * X * NormedSpace.exp (((s - s : ℝ) : ℂ) • Y) = _
    rw [sub_self, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  have e0 : f 0 = X * NormedSpace.exp ((s : ℂ) • Y) := by
    show NormedSpace.exp (((0 : ℝ) : ℂ) • Y) * X * NormedSpace.exp (((s - 0 : ℝ) : ℂ) • Y) = _
    rw [sub_zero, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul]
  rw [e1, e0, sub_zero] at hb
  rw [norm_sub_rev]
  linarith [hb]

/-- **Two-term product formula** with a commutator bound. -/
lemma two_term (X Y : 𝔹) (hX : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • X)‖ ≤ 1)
    (hY : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • Y)‖ ≤ 1)
    (hZ : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • (X + Y))‖ ≤ 1) (h : ℝ) (hh : 0 ≤ h) :
    ‖NormedSpace.exp ((h : ℂ) • X) * NormedSpace.exp ((h : ℂ) • Y) -
        NormedSpace.exp ((h : ℂ) • (X + Y))‖ ≤ h ^ 2 / 2 * ‖X * Y - Y * X‖ := by
  set C := ‖X * Y - Y * X‖ with hC
  set F : ℝ → 𝔹 := fun s => NormedSpace.exp ((s : ℂ) • X) * NormedSpace.exp ((s : ℂ) • Y) *
    NormedSpace.exp (((h - s : ℝ) : ℂ) • (X + Y)) with hF
  set F' : ℝ → 𝔹 := fun s => NormedSpace.exp ((s : ℂ) • X) *
    (X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X) *
    NormedSpace.exp (((h - s : ℝ) : ℂ) • (X + Y)) with hF'
  have hd : ∀ s, HasDerivAt F (F' s) s := by
    intro s
    have h1 := ((hasDerivAt_expR X s).mul (hasDerivAt_expR Y s)).mul
      (hasDerivAt_expR_rev (X + Y) h s)
    convert h1 using 1
    · rfl
    · rw [hF']
      simp only [Pi.mul_apply]
      noncomm_ring
  set G : ℝ → 𝔹 := fun s => F s - F 0 with hG
  have hGd : ∀ s, HasDerivAt G (F' s) s := fun s => (hd s).sub_const (F 0)
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) h, ‖F' s‖ ≤ s * C := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hhs : 0 ≤ h - s := by linarith [hs.2]
    have a1 := hX s hs0
    have a2 := hZ (h - s) hhs
    have a3 := comm_exp_bound X Y hY s hs0
    simp only [hF']
    refine (norm_mul_le _ _).trans ?_
    have a4 : ‖NormedSpace.exp ((s : ℂ) • X) *
        (X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X)‖ ≤ s * C := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖NormedSpace.exp ((s : ℂ) • X)‖ *
            ‖X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X‖
          ≤ 1 * (s * C) := mul_le_mul a1 a3 (norm_nonneg _) zero_le_one
        _ = s * C := one_mul _
    calc ‖NormedSpace.exp ((s : ℂ) • X) *
          (X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X)‖ *
          ‖NormedSpace.exp (((h - s : ℝ) : ℂ) • (X + Y))‖ ≤ (s * C) * 1 :=
          mul_le_mul a4 a2 (norm_nonneg _) (by positivity)
      _ = s * C := mul_one _
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2 * C) (s * C) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have := (h2.div_const 2).mul_const C
    have e : 2 * s / 2 * C = s * C := by ring
    rw [e] at this
    exact this
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := G) (f' := F') (a := 0)
    (b := h) (fun s _ => (hGd s).continuousAt.continuousWithinAt)
    (fun s _ => (hGd s).hasDerivWithinAt) (B := fun s => s ^ 2 / 2 * C) (B' := fun s => s * C)
    (by simp [hG]) hB hbound ⟨hh, le_refl h⟩
  have eh : F h = NormedSpace.exp ((h : ℂ) • X) * NormedSpace.exp ((h : ℂ) • Y) := by
    show NormedSpace.exp ((h : ℂ) • X) * NormedSpace.exp ((h : ℂ) • Y) *
      NormedSpace.exp (((h - h : ℝ) : ℂ) • (X + Y)) = _
    rw [sub_self, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  have e0 : F 0 = NormedSpace.exp ((h : ℂ) • (X + Y)) := by
    show NormedSpace.exp (((0 : ℝ) : ℂ) • X) * NormedSpace.exp (((0 : ℝ) : ℂ) • Y) *
      NormedSpace.exp (((h - 0 : ℝ) : ℂ) • (X + Y)) = _
    rw [sub_zero, Complex.ofReal_zero, zero_smul, zero_smul, NormedSpace.exp_zero, one_mul,
      one_mul]
  simp only [hG, eh, e0] at hfin
  exact hfin

end TwoTerm

end A3

namespace A3

open TN KR QAlgorithms A1

section Tele
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma double_sum_succ {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → ℝ) :
    ∑ e : Fin (m + 1), ∑ f : Fin (m + 1), (if e < f then c e f else 0) =
      (∑ e : Fin m, ∑ f : Fin m, if e < f then c e.castSucc f.castSucc else 0) +
        ∑ e : Fin m, c e.castSucc (Fin.last m) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true,
    lt_irrefl, if_false, add_zero]
  have h1 : ∀ f : Fin m, ¬ (Fin.last m < f.castSucc) := fun f => by
    simp [Fin.lt_def, Fin.coe_castSucc, Fin.val_last]
  simp only [h1, if_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]

/-- **Ordered product formula** in a Banach algebra, for generators of contraction semigroups
closed under addition. -/
lemma trotter_gen (G : 𝔹 → Prop) (hG0 : G 0) (hGadd : ∀ a b, G a → G b → G (a + b))
    (hGc : ∀ a, G a → ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • a)‖ ≤ 1)
    (h : ℝ) (hh : 0 ≤ h) : ∀ (m : ℕ) (X : Fin m → 𝔹), (∀ e, G (X e)) →
    ‖(List.ofFn fun e => NormedSpace.exp ((h : ℂ) • X e)).reverse.prod -
        NormedSpace.exp ((h : ℂ) • ∑ e, X e)‖ ≤
      h ^ 2 / 2 * ∑ e : Fin m, ∑ f : Fin m, if e < f then ‖X e * X f - X f * X e‖ else 0 := by
  intro m
  induction m with
  | zero => intro X _; simp [NormedSpace.exp_zero]
  | succ m ih =>
    intro X hX
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, Fin.sum_univ_castSucc, double_sum_succ]
    set S := ∑ e : Fin m, X e.castSucc with hSdef
    set Y := X (Fin.last m) with hYdef
    set P := (List.ofFn fun e : Fin m => NormedSpace.exp ((h : ℂ) • X e.castSucc)).reverse.prod
      with hPdef
    have ih' := ih (fun e => X e.castSucc) (fun e => hX _)
    have hS : G S := Finset.sum_induction _ G hGadd hG0 (fun e _ => hX _)
    have hY : G Y := hX _
    have two := two_term Y S (hGc Y hY) (hGc S hS) (hGc (Y + S) (hGadd _ _ hY hS)) h hh
    have hEY : ‖NormedSpace.exp ((h : ℂ) • Y)‖ ≤ 1 := hGc Y hY h hh
    have e : NormedSpace.exp ((h : ℂ) • Y) * P - NormedSpace.exp ((h : ℂ) • (S + Y)) =
        NormedSpace.exp ((h : ℂ) • Y) * (P - NormedSpace.exp ((h : ℂ) • S)) +
          (NormedSpace.exp ((h : ℂ) • Y) * NormedSpace.exp ((h : ℂ) • S) -
            NormedSpace.exp ((h : ℂ) • (Y + S))) := by
      rw [add_comm S Y, mul_sub]; abel
    rw [e]
    have hcomm : ‖Y * S - S * Y‖ ≤ ∑ e : Fin m, ‖X e.castSucc * Y - Y * X e.castSucc‖ := by
      have : Y * S - S * Y = ∑ e : Fin m, (Y * X e.castSucc - X e.castSucc * Y) := by
        rw [hSdef, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [this]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [norm_sub_rev]
    have b1 : ‖NormedSpace.exp ((h : ℂ) • Y) * (P - NormedSpace.exp ((h : ℂ) • S))‖ ≤
        h ^ 2 / 2 * ∑ e : Fin m, ∑ f : Fin m,
          if e < f then ‖X e.castSucc * X f.castSucc - X f.castSucc * X e.castSucc‖ else 0 := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖NormedSpace.exp ((h : ℂ) • Y)‖ * ‖P - NormedSpace.exp ((h : ℂ) • S)‖
          ≤ 1 * ‖P - NormedSpace.exp ((h : ℂ) • S)‖ :=
            mul_le_mul_of_nonneg_right hEY (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact ih'
    have b2 : ‖NormedSpace.exp ((h : ℂ) • Y) * NormedSpace.exp ((h : ℂ) • S) -
        NormedSpace.exp ((h : ℂ) • (Y + S))‖ ≤
        h ^ 2 / 2 * ∑ e : Fin m, ‖X e.castSucc * Y - Y * X e.castSucc‖ :=
      two.trans (mul_le_mul_of_nonneg_left hcomm (by positivity))
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    exact add_le_add b1 b2

end Tele

end A3

namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

section App
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma hamSup_add (H1 H2 : Matrix n n ℂ) : hamSup (H1 + H2) = hamSup H1 + hamSup H2 := by
  ext Z i j
  simp only [hamSup, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.add_mul, Matrix.mul_add, smul_eq_mul]
  ring

lemma hamSup_zero : hamSup (0 : Matrix n n ℂ) = 0 := by
  ext Z i j
  simp [hamSup]

lemma isGKSL_zero : IsGKSL (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  ⟨0, Matrix.isHermitian_zero, [], by simp [gksl, hamSup_zero]⟩

lemma isGKSL_add (L1 L2 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h1 : IsGKSL L1) (h2 : IsGKSL L2) :
    IsGKSL (L1 + L2) := by
  obtain ⟨H1, hH1, Ls1, rfl⟩ := h1
  obtain ⟨H2, hH2, Ls2, rfl⟩ := h2
  refine ⟨H1 + H2, hH1.add hH2, Ls1 ++ Ls2, ?_⟩
  simp only [gksl, hamSup_add, List.map_append, List.sum_append]
  abel

lemma iT_zero (r : ℕ) : iT (r := r) (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = 0 := by
  ext W p q; rfl

lemma iT_sub (r : ℕ) (L1 L2 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    iT (r := r) (L1 - L2) = iT L1 - iT L2 := by
  ext W p q; rfl

lemma iT_sum (r : ℕ) {m : ℕ} (L : Fin m → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) :
    iT (r := r) (∑ e, L e) = ∑ e, iT (r := r) (L e) := by
  let φ : (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) →+ (TV n r →L[ℂ] TV n r) :=
    { toFun := fun L => iT (r := r) L
      map_zero' := iT_zero r
      map_add' := fun a b => iT_add a b }
  exact map_sum φ L Finset.univ

lemma iT_list_prod (r : ℕ) (l : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) :
    iT (r := r) l.prod = (l.map fun L => iT (r := r) L).prod := by
  induction l with
  | nil => simp [iT_one]
  | cons a l ih => rw [List.prod_cons, iT_mul, ih, List.map_cons, List.prod_cons]

lemma ofReal_norm_le_dnorm (r : ℕ) (hr : 1 ≤ r) (C : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ENNReal.ofReal ‖iT (r := r) C‖ ≤ dnorm ⇑C := by
  by_cases htop : dnorm ⇑C = ⊤
  · rw [htop]; exact le_top
  · have key : ∀ M : Matrix (Fin r × n) (Fin r × n) ℂ,
        traceNorm (idTensorSuperop (R := Fin r) ⇑C M) ≤ (dnorm ⇑C).toReal * traceNorm M := by
      intro M
      by_cases hM : M = 0
      · subst hM
        have e : idTensorSuperop (R := Fin r) ⇑C 0 = 0 := by
          have := idTensor_smul' (r := r) C 0 0
          simpa using this
        rw [e, traceNorm_zero']
        simp
      · have hpos : 0 < traceNorm M := by
          rcases (traceNorm_nonneg M).lt_or_eq with h | h
          · exact h
          · exact absurd (traceNorm_eq_zero h.symm) hM
        have hle : ENNReal.ofReal (traceNorm (idTensorSuperop (R := Fin r) ⇑C M) / traceNorm M) ≤
            dnorm ⇑C := by
          unfold dnorm
          exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le M (le_iSup_of_le hM le_rfl)))
        have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
        rw [div_le_iff₀ hpos] at h2
        exact h2
    have hb : ∀ W : TV n r, ‖iT (r := r) C W‖ ≤ (dnorm ⇑C).toReal * ‖W‖ := fun W => key W
    have := ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg hb
    calc ENNReal.ofReal ‖iT (r := r) C‖ ≤ ENNReal.ofReal (dnorm ⇑C).toReal :=
          ENNReal.ofReal_le_ofReal this
      _ = dnorm ⇑C := ENNReal.ofReal_toReal htop

end App

end A3

namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

section Main
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma dnorm_le_of' (Φ : Superop n n) (c : ENNReal)
    (hc : ∀ r : ℕ, 1 ≤ r → ∀ Z : Matrix (Fin r × n) (Fin r × n) ℂ, Z ≠ 0 →
      ENNReal.ofReal (traceNorm (idTensorSuperop (R := Fin r) Φ Z) / traceNorm Z) ≤ c) :
    dnorm Φ ≤ c := by
  unfold dnorm
  exact iSup_le (fun r => iSup_le (fun hr => iSup_le (fun Z => iSup_le (fun hZ => hc r hr Z hZ))))

lemma idTensor_sub_fun (r : ℕ) (f g : Superop n n) (Z : Matrix (Fin r × n) (Fin r × n) ℂ) :
    idTensorSuperop (R := Fin r) (f - g) Z =
      idTensorSuperop (R := Fin r) f Z - idTensorSuperop (R := Fin r) g Z := by
  ext p q; rfl

/-- The `r`-level operator bound. -/
lemma main_bound (r : ℕ) {m : ℕ} (L : Fin m → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))
    (hL : ∀ e, IsGKSL (L e)) (h : ℝ) (hh : 0 ≤ h) :
    ‖iT (r := r) (List.ofFn fun e => supExp h (L e)).reverse.prod -
        iT (r := r) (supExp h (∑ e, L e))‖ ≤
      h ^ 2 / 2 * ∑ e : Fin m, ∑ f : Fin m,
        if e < f then ‖iT (r := r) (L e * L f - L f * L e)‖ else 0 := by
  have hprod : iT (r := r) (List.ofFn fun e => supExp h (L e)).reverse.prod =
      (List.ofFn fun e => NormedSpace.exp ((h : ℂ) • iT (r := r) (L e))).reverse.prod := by
    rw [iT_list_prod, List.map_reverse, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun e => iT_supExp h (L e))
  have hsum : iT (r := r) (supExp h (∑ e, L e)) =
      NormedSpace.exp ((h : ℂ) • ∑ e, iT (r := r) (L e)) := by
    rw [iT_supExp, iT_sum]
  rw [hprod, hsum]
  have hcomm : ∀ e f, iT (r := r) (L e * L f - L f * L e) =
      iT (r := r) (L e) * iT (r := r) (L f) - iT (r := r) (L f) * iT (r := r) (L e) := by
    intro e f
    rw [iT_sub, iT_mul, iT_mul]
  simp only [hcomm]
  have h1 : ‖(1 : TV n r →L[ℂ] TV n r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine trotter_gen (fun a => ∃ L', IsGKSL L' ∧ a = iT (r := r) L') ⟨0, isGKSL_zero, (iT_zero r).symm⟩
    ?_ ?_ h hh m (fun e => iT (r := r) (L e)) (fun e => ⟨L e, hL e, rfl⟩)
  · rintro a b ⟨La, hLa, rfl⟩ ⟨Lb, hLb, rfl⟩
    exact ⟨La + Lb, isGKSL_add La Lb hLa hLb, (iT_add La Lb).symm⟩
  · rintro a ⟨La, hLa, rfl⟩ u hu
    exact gksl_contr r La hLa u hu

end Main

end A3

theorem solution {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (L : Fin m → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) (hL : ∀ e, IsGKSL (L e))
    (h : ℝ) (hh : 0 ≤ h) :
    dnorm (⇑((List.ofFn fun e => supExp h (L e)).reverse.prod) - ⇑(supExp h (∑ e, L e))) ≤
      ENNReal.ofReal (h ^ 2 / 2) *
        ∑ e : Fin m, ∑ f : Fin m, if e < f then dnorm ⇑(L e * L f - L f * L e) else 0 := by
  refine A3.dnorm_le_of' _ _ (fun r hr Z hZ => ?_)
  set T := A1.iT (r := r) (List.ofFn fun e => supExp h (L e)).reverse.prod -
    A1.iT (r := r) (supExp h (∑ e, L e)) with hT
  have hpos : 0 < QAlgorithms.traceNorm Z := by
    rcases (TN.traceNorm_nonneg Z).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (TN.traceNorm_eq_zero h'.symm) hZ
  have hTZ : QAlgorithms.traceNorm (QAlgorithms.idTensorSuperop (R := Fin r)
      (⇑((List.ofFn fun e => supExp h (L e)).reverse.prod) - ⇑(supExp h (∑ e, L e))) Z) ≤
      ‖T‖ * QAlgorithms.traceNorm Z := by
    rw [A3.idTensor_sub_fun]
    have key : ∀ V : A1.TV n r, ‖T V‖ ≤ ‖T‖ * ‖V‖ := fun V => T.le_opNorm V
    exact key Z
  have hmain := A3.main_bound r L hL h hh
  set S := ∑ e : Fin m, ∑ f : Fin m,
    if e < f then ‖A1.iT (r := r) (L e * L f - L f * L e)‖ else 0 with hS
  have hratio : QAlgorithms.traceNorm (QAlgorithms.idTensorSuperop (R := Fin r)
      (⇑((List.ofFn fun e => supExp h (L e)).reverse.prod) - ⇑(supExp h (∑ e, L e))) Z) /
      QAlgorithms.traceNorm Z ≤ h ^ 2 / 2 * S := by
    rw [div_le_iff₀ hpos]
    exact hTZ.trans (mul_le_mul_of_nonneg_right hmain hpos.le)
  refine (ENNReal.ofReal_le_ofReal hratio).trans ?_
  have hS0 : ∀ e f : Fin m, 0 ≤ (if e < f then ‖A1.iT (r := r) (L e * L f - L f * L e)‖ else 0) :=
    fun e f => by split_ifs <;> simp
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  rw [hS, ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun f _ => hS0 e f)]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun f _ => hS0 e f)]
  refine Finset.sum_le_sum fun f _ => ?_
  split_ifs
  · exact A3.ofReal_norm_le_dnorm r hr _
  · simp
