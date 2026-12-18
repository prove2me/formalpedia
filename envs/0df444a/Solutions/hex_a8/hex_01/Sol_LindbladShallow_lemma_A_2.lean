-- Prove2me | solution 1 for LindbladShallow.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:31:09.946167+00:00
-- url     : https://prove2.me/submissions/cdc0f193-7e0a-4d07-857f-fb81973fd529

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

namespace A2S

open Complex

/-- `f(x) = (1 - i x/2) - (1 + i x/2) e^{-ix}` -/
noncomputable def f (x : ℝ) : ℂ := (1 - (I / 2) * x) - (1 + (I / 2) * x) * Complex.exp (-(I * x))

noncomputable def f1 (x : ℝ) : ℂ := -(I / 2) + (I / 2 - x / 2) * Complex.exp (-(I * x))

noncomputable def f2 (x : ℝ) : ℂ := (I * x / 2) * Complex.exp (-(I * x))

theorem hasDerivAt_ofReal' (x : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt

theorem hasDerivAt_expI (x : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(I * s))) (Complex.exp (-(I * x)) * (-I)) x := by
  have h1 : HasDerivAt (fun s : ℝ => -(I * (s : ℂ))) (-(I * 1)) x :=
    ((hasDerivAt_ofReal' x).const_mul I).neg
  have h2 := h1.cexp
  simpa using h2

theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (f1 x) x := by
  have hl : HasDerivAt (fun s : ℝ => (1 - (I / 2) * (s : ℂ))) (-(I / 2 * 1)) x := by
    have := ((hasDerivAt_ofReal' x).const_mul (I / 2)).const_sub 1
    simpa using this
  have hm : HasDerivAt (fun s : ℝ => (1 + (I / 2) * (s : ℂ))) (I / 2 * 1) x := by
    have := ((hasDerivAt_ofReal' x).const_mul (I / 2)).const_add 1
    simpa using this
  have hp := hm.mul (hasDerivAt_expI x)
  have := hl.sub hp
  have e1 : f = fun s : ℝ => (1 - (I / 2) * (s : ℂ)) - (1 + (I / 2) * (s : ℂ)) * Complex.exp (-(I * s)) := rfl
  have e2 : f1 x = -(I / 2 * 1) - (I / 2 * 1 * Complex.exp (-(I * x)) +
      (1 + I / 2 * (x : ℂ)) * (Complex.exp (-(I * x)) * -I)) := by
    unfold f1
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e1, e2]
  exact this

theorem hasDerivAt_f1 (x : ℝ) : HasDerivAt f1 (f2 x) x := by
  have hm : HasDerivAt (fun s : ℝ => (I / 2 - (s : ℂ) / 2)) (-(1 / 2)) x := by
    have := ((hasDerivAt_ofReal' x).div_const 2).const_sub (I / 2)
    simpa using this
  have hp := hm.mul (hasDerivAt_expI x)
  have := hp.const_add (-(I / 2))
  have e1 : f1 = fun s : ℝ => -(I / 2) + (I / 2 - (s : ℂ) / 2) * Complex.exp (-(I * s)) := rfl
  have e2 : f2 x = -(1 / 2) * Complex.exp (-(I * x)) + (I / 2 - (x : ℂ) / 2) * (Complex.exp (-(I * x)) * -I) := by
    unfold f2
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e1, e2]
  exact this

theorem norm_f2 (x : ℝ) : ‖f2 x‖ = |x| / 2 := by
  unfold f2
  rw [norm_mul, Complex.norm_exp]
  have : (-(I * (x : ℂ))).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul]
  norm_num

theorem f1_zero : f1 0 = 0 := by simp [f1]

theorem f_zero : f 0 = 0 := by simp [f]

theorem norm_f1_le (x : ℝ) (hx : 0 ≤ x) : ‖f1 x‖ ≤ x ^ 2 / 4 := by
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f1) (a := 0) (b := x)
    (f' := f2) (B := fun s => s ^ 2 / 4) (B' := fun s => s / 2)
    (fun s _ => (hasDerivAt_f1 s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_f1 s).hasDerivWithinAt)
    (by simp [f1_zero])
    (fun s => by
      have h := (hasDerivAt_pow 2 s).div_const 4
      have e : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 4 = s / 2 := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]; push_cast; ring
      rw [e] at h
      exact h)
    (fun s hs => by
      rw [norm_f2, abs_of_nonneg hs.1])
  exact this ⟨hx, le_refl x⟩

theorem norm_f_le_pos (x : ℝ) (hx : 0 ≤ x) : ‖f x‖ ≤ x ^ 3 / 12 := by
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (a := 0) (b := x)
    (f' := f1) (B := fun s => s ^ 3 / 12) (B' := fun s => s ^ 2 / 4)
    (fun s _ => (hasDerivAt_f s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_f s).hasDerivWithinAt)
    (by simp [f_zero])
    (fun s => by
      have h := (hasDerivAt_pow 3 s).div_const 12
      have e : ((3 : ℕ) : ℝ) * s ^ (3 - 1) / 12 = s ^ 2 / 4 := by
        rw [show (3 - 1 : ℕ) = 2 from rfl]; push_cast; ring
      rw [e] at h
      exact h)
    (fun s hs => norm_f1_le s hs.1)
  exact this ⟨hx, le_refl x⟩

theorem f_neg (x : ℝ) : f (-x) = starRingEnd ℂ (f x) := by
  unfold f
  simp only [map_sub, map_mul, map_add, map_one, Complex.ofReal_neg, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal, map_div₀, map_neg, map_ofNat]
  ring_nf

theorem norm_f_le (x : ℝ) : ‖f x‖ ≤ |x| ^ 3 / 12 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact norm_f_le_pos x hx
  · have h := norm_f_le_pos (-x) (by linarith)
    rw [f_neg, Complex.norm_conj] at h
    rw [abs_of_neg hx]; exact h

theorem cayley_scalar (x : ℝ) :
    ‖(1 - (I / 2) * x) / (1 + (I / 2) * x) - Complex.exp (-(I * x))‖ ≤ |x| ^ 3 / 12 := by
  have hne : (1 + (I / 2) * (x : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hn1 : 1 ≤ ‖(1 + (I / 2) * (x : ℂ))‖ := by
    have h := Complex.abs_re_le_norm (1 + (I / 2) * (x : ℂ))
    have : (1 + (I / 2) * (x : ℂ)).re = 1 := by simp
    rw [this] at h
    simpa using h
  have e : (1 - (I / 2) * x) / (1 + (I / 2) * x) - Complex.exp (-(I * x)) =
      f x / (1 + (I / 2) * x) := by
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    unfold f
    ring
  rw [e, norm_div]
  calc ‖f x‖ / ‖1 + I / 2 * ↑x‖ ≤ ‖f x‖ / 1 := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hn1
    _ = ‖f x‖ := div_one _
    _ ≤ |x| ^ 3 / 12 := norm_f_le x

end A2S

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

namespace A2

open TN
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem conj_mul (U : Matrix n n ℂ) (hUU : star U * U = 1) (v w : n → ℂ) :
    (U * Matrix.diagonal v * star U) * (U * Matrix.diagonal w * star U) =
      U * Matrix.diagonal (fun k => v k * w k) * star U := by
  rw [show U * Matrix.diagonal v * star U * (U * Matrix.diagonal w * star U) =
      U * Matrix.diagonal v * (star U * U) * Matrix.diagonal w * star U by simp only [Matrix.mul_assoc],
    hUU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem conj_affine (H : Matrix n n ℂ) (hH : H.IsHermitian) (α β : ℂ) :
    α • (1 : Matrix n n ℂ) + β • H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => α + β * (hH.eigenvalues k : ℂ)) * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : H = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hd : Matrix.diagonal (fun k => α + β * (hH.eigenvalues k : ℂ)) =
      α • (1 : Matrix n n ℂ) + β • Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU',
    Matrix.mul_smul, Matrix.smul_mul, ← hspec]

theorem spec (H : Matrix n n ℂ) (hH : H.IsHermitian) : H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hH.spectral_theorem]
  rfl

theorem exp_spec (H : Matrix n n ℂ) (hH : H.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • H) = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => Complex.exp (c * hH.eigenvalues k)) * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hunit : IsUnit U := ⟨⟨U, star U, hUU', hUU⟩, rfl⟩
  have hcH : c • H = U * Matrix.diagonal (fun k => c * (hH.eigenvalues k : ℂ)) * U⁻¹ := by
    rw [hinv]
    have := conj_affine H hH 0 c
    rw [zero_smul, zero_add] at this
    rw [this]
    simp only [zero_add]
    rfl
  rw [hcH, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
  congr 3
  funext k
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

theorem cayley_spec (H : Matrix n n ℂ) (hH : H.IsHermitian) (h : ℝ) :
    cayley ((h : ℂ) • H) = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => (1 - (Complex.I / 2) * ((h * hH.eigenvalues k : ℝ) : ℂ)) /
        (1 + (Complex.I / 2) * ((h * hH.eigenvalues k : ℝ) : ℂ))) *
      star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues
  have hne : ∀ k, (1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) ≠ 0 := by
    intro k hk
    have := congrArg Complex.re hk
    simp at this
  have h1 : (1 : Matrix n n ℂ) - (Complex.I / 2) • ((h : ℂ) • H) =
      U * Matrix.diagonal (fun k => 1 - (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) * star U := by
    have := conj_affine H hH 1 (-(Complex.I / 2 * h))
    rw [one_smul] at this
    rw [smul_smul, sub_eq_add_neg, ← neg_smul, this]
    congr 3
    funext k
    simp only [lam]
    push_cast; ring
  have h2 : (1 : Matrix n n ℂ) + (Complex.I / 2) • ((h : ℂ) • H) =
      U * Matrix.diagonal (fun k => 1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) * star U := by
    have := conj_affine H hH 1 (Complex.I / 2 * h)
    rw [one_smul] at this
    rw [smul_smul, this]
    congr 3
    funext k
    simp only [lam]
    push_cast; ring
  have h3 : ((1 : Matrix n n ℂ) + (Complex.I / 2) • ((h : ℂ) • H))⁻¹ =
      U * Matrix.diagonal (fun k => (1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ))⁻¹) * star U := by
    apply Matrix.inv_eq_right_inv
    rw [h2, conj_mul U hUU]
    have : (fun k => (1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) *
        (1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
      funext k; exact mul_inv_cancel₀ (hne k)
    rw [this, Matrix.diagonal_one, Matrix.mul_one, hUU']
  unfold cayley
  rw [h1, h3, conj_mul U hUU]
  congr 2

theorem norm_conj_diag_le (U : Matrix n n ℂ) (hUU : star U * U = 1) (hUU' : U * star U = 1) (v : n → ℂ) :
    ‖U * Matrix.diagonal v * star U‖ ≤ ‖v‖ := by
  have hU := norm_unitary_le U hUU
  have hU' : ‖star U‖ ≤ 1 := norm_unitary_le (star U) (by rw [star_star]; exact hUU')
  calc ‖U * Matrix.diagonal v * star U‖ ≤ ‖U * Matrix.diagonal v‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal v‖) * ‖star U‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖v‖) * 1 := by
        gcongr
        · rw [Matrix.l2_opNorm_diagonal]
    _ = ‖v‖ := by ring

theorem conj_unitary (U : Matrix n n ℂ) (hUU : star U * U = 1) (hUU' : U * star U = 1) (v : n → ℂ)
    (hv : ∀ k, ‖v k‖ = 1) : (U * Matrix.diagonal v * star U)ᴴ * (U * Matrix.diagonal v * star U) = 1 := by
  have e : (U * Matrix.diagonal v * star U)ᴴ = U * Matrix.diagonal (star v) * star U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      ← Matrix.star_eq_conjTranspose, star_star, ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  rw [e, conj_mul U hUU]
  have : (fun k => (star v) k * v k) = fun _ => (1 : ℂ) := by
    funext k
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hv k]
    simp
  rw [this, Matrix.diagonal_one, Matrix.mul_one, hUU']

theorem eig_le (H : Matrix n n ℂ) (hH : H.IsHermitian) (k : n) : |hH.eigenvalues k| ≤ ‖H‖ := by
  set u := ⇑(hH.eigenvectorBasis k)
  have hu : H *ᵥ u = (hH.eigenvalues k : ℂ) • u := by
    rw [hH.mulVec_eigenvectorBasis]; rfl
  have hn : vn u = 1 := by
    unfold vn
    exact (hH.eigenvectorBasis).orthonormal.1 k
  have h := vn_mulVec H u
  rw [hu, hn, mul_one] at h
  have : vn ((hH.eigenvalues k : ℂ) • u) = |hH.eigenvalues k| := by
    unfold vn
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    unfold vn at hn
    rw [hn, mul_one]
  rw [this] at h
  exact h

end A2

namespace A2

open scoped Matrix.Norms.L2Operator

theorem main {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.IsHermitian) (h : ℝ) (hh : 0 ≤ h) (hhH : h * opNorm H ≤ 1) :
    opNorm (cayley ((h : ℂ) • H) - NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H)) ≤
        h ^ 3 * opNorm H ^ 3 / 12 ∧
      dnorm (QAlgorithms.conjSuperop (cayley ((h : ℂ) • H)) - ⇑(supExp h (hamSup H))) ≤
        ENNReal.ofReal (h ^ 3 * opNorm H ^ 3 / 6)
:= by
  set U := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hC := A2.cayley_spec H hH h
  have hE := A2.exp_spec H hH (-(Complex.I * (h : ℂ)))
  set cay : n → ℂ := fun k => (1 - (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) /
    (1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) with hcay
  set ex : n → ℂ := fun k => Complex.exp (-(Complex.I * (h : ℂ)) * lam k) with hex
  have hdiff : cayley ((h : ℂ) • H) - NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H) =
      U * Matrix.diagonal (fun k => cay k - ex k) * star U := by
    rw [hC, hE, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hHn := norm_nonneg H
  have hv : ∀ k, ‖cay k - ex k‖ ≤ h ^ 3 * ‖H‖ ^ 3 / 12 := by
    intro k
    have h1 := A2S.cayley_scalar (h * lam k)
    have e : ex k = Complex.exp (-(Complex.I * ((h * lam k : ℝ) : ℂ))) := by
      simp only [hex]; push_cast; ring_nf
    rw [e]
    refine h1.trans ?_
    have hl := A2.eig_le H hH k
    have hab : |h * lam k| ≤ h * ‖H‖ := by
      rw [abs_mul, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left hl hh
    have h0 : 0 ≤ |h * lam k| := abs_nonneg _
    have : |h * lam k| ^ 3 ≤ (h * ‖H‖) ^ 3 := by gcongr
    calc |h * lam k| ^ 3 / 12 ≤ (h * ‖H‖) ^ 3 / 12 := by gcongr
      _ = h ^ 3 * ‖H‖ ^ 3 / 12 := by ring
  have part1 : ‖cayley ((h : ℂ) • H) - NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H)‖ ≤
      h ^ 3 * ‖H‖ ^ 3 / 12 := by
    rw [hdiff]
    refine (A2.norm_conj_diag_le U hUU hUU' _).trans ?_
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hv
  refine ⟨part1, ?_⟩
  have hcay1 : ∀ k, ‖cay k‖ = 1 := by
    intro k
    simp only [hcay]
    have hne : (1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) ≠ 0 := by
      intro hk
      have := congrArg Complex.re hk
      simp at this
    have hc : (1 - (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) =
        starRingEnd ℂ (1 + (Complex.I / 2) * ((h * lam k : ℝ) : ℂ)) := by
      rw [map_add, map_one, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [norm_div, hc, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]
  have hex1 : ∀ k, ‖ex k‖ = 1 := by
    intro k
    simp only [hex]
    rw [Complex.norm_exp]
    have : (-(Complex.I * (h : ℂ)) * (lam k : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero]
  have hCu : (cayley ((h : ℂ) • H))ᴴ * cayley ((h : ℂ) • H) = 1 := by
    rw [hC]; exact A2.conj_unitary U hUU hUU' _ hcay1
  have hEu : (NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H))ᴴ *
      NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H) = 1 := by
    rw [hE]; exact A2.conj_unitary U hUU hUU' _ hex1
  have hsup : ⇑(supExp h (hamSup H)) =
      QAlgorithms.conjSuperop (NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H)) := by
    funext Z
    rw [SE2.supExp_ham H hH h Z]
    rfl
  rw [hsup]
  refine (KR.dnorm_conj_sub _ _ hCu hEu).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have : ‖cayley ((h : ℂ) • H) - NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H)‖ ≤
      h ^ 3 * ‖H‖ ^ 3 / 12 := part1
  change 2 * ‖cayley ((h : ℂ) • H) - NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H)‖ ≤ h ^ 3 * ‖H‖ ^ 3 / 6
  linarith

end A2

/-- **Lemma A.2** (Hamiltonian Cayley approximation; arXiv:2610.05362, held version
sha256 8f4637ef…, p.59). For `H = H†`, `h ≥ 0` and `h‖H‖ ≤ 1`, let
`C_H(h) := (I − ihH/2)(I + ihH/2)^{−1}`. Then
`‖C_H(h) − e^{−ihH}‖ ≤ h³‖H‖³/12` and `‖Ad_{C_H(h)} − e^{hℋ_H}‖_⋄ ≤ h³‖H‖³/6` (61),
with `ℋ_H(Z) = −i[H, Z]` and `Ad_U(Z) = UZU†`. -/
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.IsHermitian) (h : ℝ) (hh : 0 ≤ h) (hhH : h * opNorm H ≤ 1) :
    opNorm (cayley ((h : ℂ) • H) - NormedSpace.exp ((-(Complex.I * (h : ℂ))) • H)) ≤
        h ^ 3 * opNorm H ^ 3 / 12 ∧
      dnorm (QAlgorithms.conjSuperop (cayley ((h : ℂ) • H)) - ⇑(supExp h (hamSup H))) ≤
        ENNReal.ofReal (h ^ 3 * opNorm H ^ 3 / 6)
:=
  A2.main H hH h hh hhH
