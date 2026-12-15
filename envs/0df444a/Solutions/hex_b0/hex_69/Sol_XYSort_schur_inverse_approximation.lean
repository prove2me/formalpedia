-- Prove2me | solution 1 for XYSort.schur_inverse_approximation
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:19:50.097075+00:00
-- url     : https://prove2.me/submissions/718b111f-832f-4b87-832a-f73073a6e4b8

import Definitions.hex_e9.hex_d3.Def_XYSchur
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
## Claim A.1, numerical guarantee for the recursive solver

We bound the loss from entrywise rounding, prove the exact Schur
complement identity and its stability under perturbation, and propagate
these estimates through the recursion at the stated precision.
-/

namespace XYSort.Projection
open Matrix Finset
open scoped Matrix.Norms.L2Operator

theorem roundDyadic_error (b : ℕ) (x : ℝ) :
    |roundDyadic b x - x| ≤ 1 / (2:ℝ)^b := by
  unfold roundDyadic
  have h : (0:ℝ) < 2^b := by positivity
  rw [abs_sub_comm,sub_div' h.ne',abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) h.le

variable {ι κ : Type}

theorem roundMatrix_symm (b : ℕ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (roundMatrix b A).IsSymm :=
  hA.map _

theorem roundMatrix_dyadic (b : ℕ) (A : Matrix ι κ ℝ) :
    ∃ Z : Matrix ι κ ℤ, ∀ i j, roundMatrix b A i j = (Z i j : ℝ) / 2^b :=
  ⟨A.map (fun x => round (x * (2:ℝ)^b)),fun _ _ => rfl⟩

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Cauchy-Schwarz applied to each row converts a uniform entry bound
into an operator norm bound, also for a rectangular block. -/
theorem opNorm_le_of_entries (A : Matrix ι κ ℝ) {k : ℕ} {δ : ℝ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k)
    (hδ : 0 ≤ δ) (hentry : ∀ i j, |A i j| ≤ δ) :
    ‖A‖ ≤ k * δ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ≤ k * δ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  have hrow' : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hrow
  have hcol' : (Fintype.card κ : ℝ) ≤ k := by exact_mod_cast hcol
  have row (i : ι) : ∑ j, (A i j)^2 ≤ k * δ^2 := by
    calc
      _ ≤ ∑ _j : κ, δ^2 := by
        apply sum_le_sum
        intro j _
        exact sq_le_sq.mpr ((hentry i j).trans (le_abs_self _))
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcol' (sq_nonneg _)
  have normx : (∑ j, (x.ofLp j)^2) = ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ _i : ι, k * δ^2 * ‖x‖^2 := by
      apply sum_le_sum
      intro i _
      simp only [Real.norm_eq_abs,sq_abs]
      exact (sum_mul_sq_le_sq_mul_sq univ (A i) x.ofLp).trans
        (mul_le_mul (row i) normx.le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    _ ≤ k * (k * δ^2 * ‖x‖^2) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hrow' (by positivity)
    _ = _ := by ring

theorem roundMatrix_error (b : ℕ) (A : Matrix ι κ ℝ) {k : ℕ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k) :
    ‖roundMatrix b A - A‖ ≤ (k:ℝ) / 2^b := by
  rw [div_eq_mul_one_div]
  exact opNorm_le_of_entries _ hrow hcol (by positivity)
    (fun i j => roundDyadic_error b (A i j))

variable [DecidableEq ι]

end XYSort.Projection

/-! Appendix A.5. Exact block inversion and the two recursive systems. -/
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def X (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) :=
  fromBlocks A C Cᵀ J

variable {A U : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J V : Matrix κ κ ℝ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_A (h : (X A C J).PosDef) : A.PosDef :=
  h.submatrix (Sum.inl_injective (β := κ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_J (h : (X A C J).PosDef) : J.PosDef :=
  h.submatrix (Sum.inr_injective (α := ι))

theorem L_unit (U : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : IsUnit (L U C) := by
  let W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 (U*C) 0 1
  have hw : W * L U C = 1 := by simp [W,L,fromBlocks_multiply]
  have hw' : L U C * W = 1 := by simp [W,L,fromBlocks_multiply]
  exact ⟨⟨_,W,hw',hw⟩,rfl⟩

theorem eliminate (h : (X A C J).PosDef) :
    X A C J * L A⁻¹ C = fromBlocks A 0 Cᵀ (Y C J A⁻¹) := by
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  simp [X,L,fromBlocks_multiply,Y,← Matrix.mul_assoc,hA,sub_eq_neg_add]

theorem diagonalize (h : (X A C J).PosDef) :
    (L A⁻¹ C)ᵀ * X A C J * L A⁻¹ C = middle A (Y C J A⁻¹) := by
  have hA := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  rw [Matrix.mul_assoc,eliminate h]
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,ht,Matrix.mul_assoc,hA]

theorem pos_Y (h : (X A C J).PosDef) : (Y C J A⁻¹).PosDef := by
  have hp := h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (L_unit A⁻¹ C))
  rw [conjTranspose_eq_transpose_of_trivial,diagonalize h] at hp
  exact hp.submatrix (Sum.inr_injective (α := ι))

/-- The displayed block inverse of Claim A.1. -/
theorem inverse_formula (h : (X A C J).PosDef) :
    (X A C J)⁻¹ = combine C A⁻¹ (Y C J A⁻¹)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [combine,← Matrix.mul_assoc,← Matrix.mul_assoc,eliminate h]
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have hV := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_Y h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,hA,hV,ht]

/-- The lower-right panel is the inverse Schur complement. -/
theorem inverse_22 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inr Sum.inr = (Y C J A⁻¹)⁻¹ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

end
end XYSort.Schur

/-! Appendix A.5. The two smaller matrices inherit the same operator
norm and inverse norm bounds as their parent. -/
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

private theorem norm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have h : ‖diagonal (fun _ : ι => (1:ℝ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact norm_one.le
  simpa using h

private theorem col_embed_norm (e : κ → ι) (he : Function.Injective e) :
    ‖(1 : Matrix ι ι ℝ).submatrix id e‖ ≤ 1 := by
  let Z := (1 : Matrix ι ι ℝ).submatrix id e
  have gram : Zᴴ * Z = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold Z
    rw [transpose_submatrix,transpose_one,← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul,submatrix_one _ he]
  have hh := l2_opNorm_conjTranspose_mul_self Z
  rw [gram] at hh
  change ‖Z‖ ≤ 1
  nlinarith [norm_one_le (ι := κ),sq_nonneg (‖Z‖-1)]

/-- Restricting the domain and codomain to coordinate subsets does not
increase the Euclidean operator norm, including for rectangular blocks. -/
theorem norm_submatrix_le (M : Matrix ι ι ℝ) {e : κ → ι} {f : τ → ι}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖M.submatrix e f‖ ≤ ‖M‖ := by
  let R := (1 : Matrix ι ι ℝ).submatrix id e
  let S := (1 : Matrix ι ι ℝ).submatrix id f
  have eq : Rᴴ * M * S = M.submatrix e f := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold R S
    rw [transpose_submatrix,transpose_one]
    have el : (1 : Matrix ι ι ℝ).submatrix e id * M = M.submatrix e id := by
      simpa using (submatrix_mul (1 : Matrix ι ι ℝ) M e id id Function.bijective_id).symm
    rw [el,← submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_one]
  have hr : ‖Rᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose _).le.trans (col_embed_norm e he)
  have hs : ‖S‖ ≤ 1 := col_embed_norm f hf
  rw [← eq]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)))

local notation "op₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem inner_nonneg {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪op₂ A x, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,star_trivial]
  simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg x.ofLp

private theorem inner_symm {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x y : EuclideanSpace ℝ ι) : ⟪op₂ A y, x⟫ = ⟪op₂ A x, y⟫ := by
  have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.isHermitian.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_toEuclideanCLM,ofLp_toEuclideanCLM,star_trivial,star_trivial,
    dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

/-- Norm monotonicity in the positive semidefinite order. The real
polarization inequality follows by testing positivity at x-y. -/
theorem norm_le_of_psd {A B : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hab : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have bound (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
      ⟪op₂ A x,x⟫ ≤ ‖B‖ := by
    have h := inner_nonneg hab x
    rw [map_sub,_root_.sub_apply,inner_sub_left,sub_nonneg] at h
    refine h.trans ((le_abs_self _).trans ?_)
    have hu := (op₂ B).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM,hx,mul_one] at hu
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by rwa [hx,mul_one])
  rw [← l2_opNorm_toEuclideanCLM A]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _)
  intro x y hx hy
  change ⟪op₂ A x,y⟫ ≤ ‖B‖
  have h := inner_nonneg ha (x-y)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,inner_symm ha x y] at h
  linarith only [h,bound x hx,bound y hy]

variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ} {Λ : ℝ}

/-- The Schur complement is bounded above by the trailing principal block. -/
theorem norm_Y (h : (X A C J).PosDef) :
    ‖Y C J A⁻¹‖ ≤ ‖X A C J‖ := by
  have hj := norm_submatrix_le (X A C J) (Sum.inr_injective (α := ι)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inr Sum.inr = J by rfl] at hj
  refine (norm_le_of_psd (pos_Y h).posSemidef ?_).trans hj
  rw [Y,sub_sub_cancel]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_A h).inv.posSemidef.conjTranspose_mul_mul_same C

/-- The extra term in the top-left block of the inverse is positive semidefinite. -/
theorem inverse_11 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inl Sum.inl =
      A⁻¹ + (A⁻¹*C) * (Y C J A⁻¹)⁻¹ * (A⁻¹*C)ᵀ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

/-- The inverse of the leading block is bounded above by the leading
block of the inverse. -/
theorem norm_A_inv (h : (X A C J).PosDef) :
    ‖A⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  have ha := norm_submatrix_le (X A C J)⁻¹
    (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  refine (norm_le_of_psd (pos_A h).inv.posSemidef ?_).trans ha
  rw [inverse_11 h,add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_Y h).inv.posSemidef.mul_mul_conjTranspose_same (A⁻¹*C)

theorem norm_Y_inv (h : (X A C J).PosDef) :
    ‖(Y C J A⁻¹)⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  rw [← inverse_22 h]
  exact norm_submatrix_le _ Sum.inr_injective Sum.inr_injective

/-- Exact inheritance of the spectral bounds in Claim A.1 for both
recursive inputs, and a bound for the coupling block. -/
theorem recursive_bounds (h : (X A C J).PosDef)
    (hx : ‖X A C J‖ ≤ Λ) (hi : ‖(X A C J)⁻¹‖ ≤ Λ) :
    A.PosDef ∧ (Y C J A⁻¹).PosDef ∧
    ‖A‖ ≤ Λ ∧ ‖A⁻¹‖ ≤ Λ ∧ ‖Y C J A⁻¹‖ ≤ Λ ∧ ‖(Y C J A⁻¹)⁻¹‖ ≤ Λ ∧ ‖C‖ ≤ Λ := by
  have ha := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  rw [show (X A C J).submatrix Sum.inl Sum.inl = A by rfl] at ha
  have hc := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inl Sum.inr = C by rfl] at hc
  exact ⟨pos_A h,pos_Y h,ha.trans hx,(norm_A_inv h).trans hi,
    (norm_Y h).trans hx,(norm_Y_inv h).trans hi,hc.trans hx⟩

end
end XYSort.Schur

/-! Appendix A.5, Claim A.1. Perturbing the three factors of the block inverse. -/
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U U' : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {V V' : Matrix κ κ ℝ}
variable {Λ r e₁ e₂ γ : ℝ}

private def euc {α : Type} (v : α → ℝ) : EuclideanSpace ℝ α := WithLp.toLp 2 v

omit [DecidableEq ι] [DecidableEq κ] in
private lemma split_norm (x : ι ⊕ κ → ℝ) :
    ‖euc x‖ ^ 2 = ‖euc (x ∘ Sum.inl)‖ ^ 2 + ‖euc (x ∘ Sum.inr)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  rfl

omit [DecidableEq ι] in
private lemma block_apply_le (h : ‖C‖ ≤ r) (x : κ → ℝ) :
    ‖euc (C *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2 := by
  have hr := (norm_nonneg _).trans h
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mpr
  exact (l2_opNorm_mulVec C (euc x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma blocks_norm_le {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖euc (A *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2) :
    ‖A‖ ≤ r := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow]
  exact h x.ofLp

theorem norm_middle_le (hU : ‖U‖ ≤ r) (hV : ‖V‖ ≤ r) :
    ‖middle U V‖ ≤ r := by
  apply blocks_norm_le ((norm_nonneg U).trans hU)
  intro x
  rw [middle, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    split_norm, split_norm x, mul_add]
  exact add_le_add (block_apply_le hU _) (block_apply_le hV _)

private lemma norm_upper_le (C : Matrix ι κ ℝ) :
    ‖fromBlocks (0 : Matrix ι ι ℝ) C 0 (0 : Matrix κ κ ℝ)‖ ≤ ‖C‖ := by
  apply blocks_norm_le (norm_nonneg _)
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_mulVec, zero_add, zero_add,
    split_norm, split_norm x, mul_add]
  have h : euc (0 : κ → ℝ) = 0 := WithLp.toLp_zero 2
  change ‖euc (C *ᵥ (x ∘ Sum.inr))‖ ^ 2 + ‖euc (0 : κ → ℝ)‖ ^ 2 ≤ _
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact (block_apply_le (le_refl ‖C‖) _).trans (le_add_of_nonneg_left (by positivity))

theorem norm_middle_sub_le (hU : ‖U' - U‖ ≤ e₁) (hV : ‖V' - V‖ ≤ e₂) :
    ‖middle U' V' - middle U V‖ ≤ e₁ + e₂ := by
  have eq : middle U' V' - middle U V = middle (U' - U) (V' - V) := by
    simp only [middle,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_zero]
  rw [eq]
  exact norm_middle_le (hU.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hV)))
    (hV.trans (le_add_of_nonneg_left ((norm_nonneg _).trans hU)))

private lemma identity_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
  rw [conjTranspose_one, Matrix.one_mul] at eq
  nlinarith [sq_nonneg (‖(1 : Matrix ι ι ℝ)‖ - 1)]

theorem norm_L_le (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ 2 * Λ) (hC : ‖C‖ ≤ Λ) :
    ‖L U C‖ ≤ 3 * Λ ^ 2 := by
  have eq : L U C =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) +
        fromBlocks (0 : Matrix ι ι ℝ) (-(U*C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [← fromBlocks_one, fromBlocks_add]
    simp [L]
  rw [eq]
  apply (norm_add_le _ _).trans
  have h : ‖U*C‖ ≤ 2 * Λ * Λ :=
    (l2_opNorm_mul U C).trans (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))
  have h' := norm_upper_le (-(U*C))
  rw [norm_neg] at h'
  exact (add_le_add identity_le (h'.trans h)).trans (by nlinarith)

theorem norm_L_sub_le (hU : ‖U' - U‖ ≤ e₁) (hC : ‖C‖ ≤ Λ) :
    ‖L U' C - L U C‖ ≤ Λ * e₁ := by
  have eq : L U' C - L U C =
      fromBlocks (0 : Matrix ι ι ℝ) (-((U' - U) * C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [Matrix.sub_mul]
    simp [L,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,add_comm]
  rw [eq, mul_comm Λ]
  apply (norm_upper_le _).trans
  rw [norm_neg]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))

private lemma transposed_norm (U : Matrix ι ι ℝ) : ‖Uᵀ‖ = ‖U‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private lemma mul_norm {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma change_factors {A B A' B' : Matrix ι ι ℝ} {a b u v : ℝ}
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hB : ‖B‖ ≤ b) (hB' : ‖B'‖ ≤ b)
    (dA : ‖A' - A‖ ≤ u) (dB : ‖B' - B‖ ≤ v) :
    ‖A' * B' * A'ᵀ - A * B * Aᵀ‖ ≤ u*b*a + a*v*a + a*b*u := by
  have step : A' * B' * A'ᵀ - A * B * Aᵀ =
      ((A' - A) * B' * A'ᵀ + A * (B' - B) * A'ᵀ) + A * B * (A'ᵀ - Aᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have tA' : ‖A'ᵀ‖ ≤ a := (transposed_norm _).trans_le hA'
  have tΔ : ‖A'ᵀ - Aᵀ‖ ≤ u := by rw [← transpose_sub, transposed_norm]; exact dA
  rw [step]
  refine (norm_add_le _ _).trans (add_le_add ?_ (mul_norm (mul_norm hA hB) tΔ))
  exact (norm_add_le _ _).trans
    (add_le_add (mul_norm (mul_norm dA hB') tA') (mul_norm (mul_norm hA dB) tA'))

/-- Error before the last rounding, allowing the second inverse to inherit
the perturbation of its input Schur complement. -/
theorem combine_error (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ Λ) (hV : ‖V‖ ≤ Λ) (hC : ‖C‖ ≤ Λ)
    (h₁ : ‖U' - U‖ ≤ e₁) (h₂ : ‖V' - V‖ ≤ e₂ + Λ^2 * (Λ^2 * e₁ + γ))
    (s₁ : e₁ ≤ Λ) (s₂ : e₂ + Λ^2 * (Λ^2 * e₁ + γ) ≤ Λ) :
    ‖combine C U' V' - combine C U V‖ ≤
      12 * Λ^4 * e₁ + 9 * Λ^4 * (e₁ + e₂ + Λ^2 * (Λ^2 * e₁ + γ)) := by
  have u : ‖U‖ ≤ 2 * Λ := by linarith
  have v : ‖V‖ ≤ 2 * Λ := by linarith
  have u' : ‖U'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add U' U, hU, h₁, s₁]
  have v' : ‖V'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add V' V, hV, h₂, s₂]
  exact (change_factors (norm_L_le hΛ u hC) (norm_L_le hΛ u' hC)
    (norm_middle_le u v) (norm_middle_le u' v') (norm_L_sub_le h₁ hC)
    (norm_middle_sub_le h₁ h₂)).trans (le_of_eq (by ring))

end
end XYSort.Schur

/-! Appendix A.5. Perturbing the input to the second recursive inversion. -/
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : Matrix ι κ ℝ} {U U' : Matrix ι ι ℝ}
    {J Z W V' : Matrix κ κ ℝ} {s Λ e₁ e₂ γ : ℝ}

local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)

/-- The first inversion contributes two factors of the off-diagonal block.
Rounding the second input adds γ. -/
theorem input_error (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁)
    (hr : ‖W - Y C J U'‖ ≤ γ) : ‖W - Y C J U‖ ≤ Λ^2*e₁ + γ := by
  have hCt : ‖Cᵀ‖ ≤ Λ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
    exact hC
  have hl := (norm_nonneg _).trans hC
  have hu := (norm_nonneg _).trans hU
  have diff : Y C J U' - Y C J U = Cᵀ * (U-U') * C := by
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_cancel_left]
  have hdiff : ‖Y C J U' - Y C J U‖ ≤ Λ^2*e₁ := by
    rw [diff]
    have h₁ : ‖Cᵀ * (U-U')‖ ≤ Λ*e₁ := (l2_opNorm_mul _ _).trans
      (mul_le_mul hCt ((norm_sub_rev _ _).le.trans hU) (norm_nonneg _) hl)
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul h₁ hC (norm_nonneg _) (mul_nonneg hl hu)).trans_eq
      (by ring))
  rw [← sub_add_sub_cancel W (Y C J U') (Y C J U),add_comm (Λ^2*e₁)]
  exact (norm_add_le _ _).trans (add_le_add hr hdiff)

/-- Specialize the input estimate to b-bit entrywise dyadic rounding.
Using the same rounding rule on both halves preserves symmetry. -/
theorem rounded_input (b : ℕ) {k : ℕ} (hk : Fintype.card κ ≤ k)
    (hJ : Jᵀ = J) (hsym : U'ᵀ = U') (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁) :
    let W := Projection.roundMatrix b (Y C J U')
    Wᵀ = W ∧ ‖W - Y C J U‖ ≤ Λ^2*e₁ + (k:ℝ)/2^b := by
  have h : (Y C J U')ᵀ = Y C J U' := by
    rw [Y,transpose_sub,hJ,transpose_mul,transpose_mul,hsym,transpose_transpose,Matrix.mul_assoc]
  exact ⟨Projection.roundMatrix_symm b h,
    input_error hC hU (Projection.roundMatrix_error b _ hk hk)⟩

private theorem quadratic_upper (hz : ‖Z‖ ≤ s) (x : EuclideanSpace ℝ κ) :
    ⟪x, T Z x⟫ ≤ s * ‖x‖^2 := by
  have h := (T Z).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have le := h.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left le (norm_nonneg x)).trans_eq (by ring))

/-- Test positivity on s x − Z⁻¹x to deduce a lower bound on the quadratic
form directly from the inverse norm. -/
theorem quadratic_lower (hs : 0 < s) (hZ : Z.PosDef) (hi : ‖Z⁻¹‖ ≤ s)
    (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ s * ⟪x, T Z x⟫ := by
  let y := T Z⁻¹ x
  have hzy : T Z y = x := by
    unfold y
    rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv Z ((isUnit_iff_isUnit_det _).mp hZ.isUnit),
      map_one,one_apply_eq_self]
  have hmove : ⟪y, T Z x⟫ = ‖x‖^2 := by
    have h := ContinuousLinearMap.adjoint_inner_right (T Z) y x
    rwa [← ContinuousLinearMap.star_eq_adjoint,← map_star,star_eq_conjTranspose,
      hZ.isHermitian.eq,hzy,real_inner_self_eq_norm_sq] at h
  have hnonneg (z : EuclideanSpace ℝ κ) : 0 ≤ ⟪z, T Z z⟫ := by
    rw [inner_toEuclideanCLM]
    simpa only [star_trivial] using hZ.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  have h := hnonneg (s • x - y)
  rw [map_sub,map_smul,hzy] at h
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hmove,real_inner_self_eq_norm_sq] at h
  have he : ⟪y,x⟫ ≤ s*‖x‖^2 := (real_inner_comm x y).le.trans (quadratic_upper hi x)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,he]

private theorem pos_of_quadratic (hs : 0 < s) (hw : Wᵀ = W)
    (h : ∀ x : EuclideanSpace ℝ κ, ‖x‖^2 ≤ s * ⟪x,T W x⟫) :
    W.PosDef ∧ ‖W⁻¹‖ ≤ s := by
  have hW : W.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hw) ?_
    intro v hv
    let x := WithLp.toLp 2 v
    have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
    have hpos := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (h x)
    have he := pos_of_mul_pos_right hpos hs.le
    rw [inner_toEuclideanCLM] at he
    simpa only [star_trivial] using he
  refine ⟨hW,?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hs.le ?_
  intro x
  by_cases hz : T W⁻¹ x = 0
  · rw [hz,norm_zero]
    positivity
  have hq := h (T W⁻¹ x)
  rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv W ((isUnit_iff_isUnit_det _).mp hW.isUnit),
    map_one,one_apply_eq_self] at hq
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = ‖T W⁻¹ x‖^2 := (sq _).symm
    _ ≤ _ := hq
    _ ≤ s * (‖T W⁻¹ x‖ * ‖x‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs.le
    _ = _ := by ring

/-- The next level doubles the allowed norm and inverse norm. This amount
of slack preserves positive definiteness of the rounded Schur complement. -/
theorem perturb_bounds (hs : 1 ≤ s) (hl : 2*s ≤ Λ) (hZ : Z.PosDef)
    (hz : ‖Z‖ ≤ s) (hi : ‖Z⁻¹‖ ≤ s) (hw : Wᵀ = W) (he : ‖W-Z‖ ≤ 1/(2*Λ)) :
    W.PosDef ∧ ‖W‖ ≤ 2*s ∧ ‖W⁻¹‖ ≤ 2*s := by
  have sp : 0 < s := by linarith
  have h2 : 0 < 2*s := by positivity
  have hsmall : ‖W-Z‖ ≤ 1/(2*s) :=
    he.trans (one_div_le_one_div_of_le h2 (by linarith))
  have q (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ 2*s * ⟪x,T W x⟫ := by
    have hlo := quadratic_lower sp hZ hi x
    have hup := quadratic_upper ((norm_sub_rev Z W).le.trans hsmall) x
    rw [map_sub,_root_.sub_apply,inner_sub_right] at hup
    have hp := mul_le_mul_of_nonneg_left hup h2.le
    rw [← mul_assoc (2*s) (1/(2*s)),mul_one_div,div_self h2.ne',one_mul] at hp
    linarith only [hp,hlo]
  obtain ⟨hp,hwi⟩ := pos_of_quadratic h2 hw q
  have he1 : 1/(2*s) ≤ 1 := one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq (by simp)
  exact ⟨hp,(norm_le_norm_sub_add W Z).trans (by linarith),hwi⟩

/-- Error in the second inverse relative to the exact Schur complement,
including the recursive error measured on the perturbed input. -/
theorem second_error (hZ : Z.PosDef) (hW : W.PosDef)
    (hz : ‖Z⁻¹‖ ≤ Λ) (hw : ‖W⁻¹‖ ≤ Λ)
    (he : ‖W-Z‖ ≤ Λ^2*e₁+γ) (hv : ‖V' - W⁻¹‖ ≤ e₂) :
    ‖V' - Z⁻¹‖ ≤ e₂ + Λ^2*(Λ^2*e₁+γ) := by
  rw [← sub_add_sub_cancel V' W⁻¹ Z⁻¹]
  apply (norm_add_le _ _).trans
  refine add_le_add hv ?_
  rw [Matrix.inv_sub_inv (iff_of_true hW.isUnit hZ.isUnit)]
  have hp := (norm_nonneg _).trans hw
  have hd := (norm_nonneg _).trans he
  have h₁ : ‖W⁻¹ * (Z-W)‖ ≤ Λ*(Λ^2*e₁+γ) :=
    (norm_mul_le _ _).trans (mul_le_mul hw ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) hp)
  exact (norm_mul_le _ _).trans ((mul_le_mul h₁ hz (norm_nonneg _) (mul_nonneg hp hd)).trans_eq
    (by ring))

end XYSort.Schur

/-! Claim A.1. Scalar error propagation and explicit dyadic bit budgets. -/
namespace XYSort.Schur
noncomputable section

def scale (h g : ℕ) := (2:ℝ)^(h+g+1)
def K (Λ : ℝ) := 64*Λ^8
def gamma (d b : ℕ) := (d:ℝ) / 2^b
def budget (Λ γ : ℝ) (r : ℕ) := (3*K Λ)^r * γ

theorem dyadic_size (d a h input : ℕ) :
    input ≤ dyadicBits d a h input ∧
    dyadicBits d a h input ≤ input + 16*(a+h+1)*(depth d+1)^2 := by
  let g := depth d
  have hreq : requiredBits a h g ≤ 16*(a+h+1)*(g+1)^2 := by
    calc
      _ ≤ requiredBits a h g +
          (16*a*g^2+32*a*g+15*a+16*h*g^2+24*h*g+12*h+8*g^2+11*g+8) := Nat.le_add_right _ _
      _ = _ := by unfold requiredBits; ring
  exact ⟨le_max_left _ _,max_le (Nat.le_add_right _ _) (hreq.trans (Nat.le_add_left _ _))⟩

theorem scale_one (h g : ℕ) : 1 ≤ scale h g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem rounding_bits {d a h g b : ℕ} (hd : d ≤ 2^g) (hb : requiredBits a h g ≤ b) :
    budget (scale h g) (gamma d b) g ≤ 1/(2^(a+4)*(scale h g)^4) := by
  let t := h+g+1
  have aux : 3*K (scale h g) ≤ (2:ℝ)^(8+8*t) := by
    rw [pow_add,Nat.mul_comm 8 t,pow_mul]
    change 3*(64*((2:ℝ)^t)^8) ≤ _
    exact (show 3*(64*((2:ℝ)^t)^8) = 192*((2:ℝ)^t)^8 by ring).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have count : (d:ℝ) ≤ (2:ℝ)^g := by exact_mod_cast hd
  have powB : 2^(a+4)*(scale h g)^4 * (2:ℝ)^g * ((2:ℝ)^(8+8*t))^g ≤ 2^b := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
    unfold requiredBits scale t
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,Nat.mul_comm 4 (h+g+1)]
  have hpow := pow_le_pow_left₀ (by unfold K; positivity : 0 ≤ 3*K (scale h g)) aux g
  have pos : 0 < scale h g := lt_of_lt_of_le zero_lt_one (scale_one h g)
  rw [budget,gamma,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = 2^(a+4)*(scale h g)^4 * (d:ℝ) * (3*K (scale h g))^g := by ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left count (by positivity)) hpow
      (by unfold K; positivity) (by positivity)).trans powB

/-- The invariant used by every level. It is uniform over the depths
and all smaller matrix orders occurring in the recursion. -/
structure Safe (Λ γ : ℝ) (a g : ℕ) : Prop where
  one : 1 ≤ Λ
  nonneg : 0 ≤ γ
  cap : budget Λ γ g ≤ 1/(2^(a+4)*Λ^4)

theorem dyadic_safe (d a h input : ℕ) :
    Safe (scale h (depth d)) (gamma d (dyadicBits d a h input)) a (depth d) :=
  ⟨scale_one _ _,by unfold gamma; positivity,
    rounding_bits (Nat.le_pow_clog (by decide) _) (le_max_right _ _)⟩

variable {Λ γ e₁ e₂ : ℝ} {a g r j : ℕ}

theorem budget_mono (hl : 1 ≤ Λ) (hg : 0 ≤ γ) : Monotone (budget Λ γ) := by
  have h : 1 ≤ 3*K Λ := by unfold K; linarith only [one_le_pow₀ (n:=8) hl]
  exact fun _ _ hle => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hle) hg

theorem leaf_bound (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (r : ℕ) : γ ≤ budget Λ γ r := by
  simpa [budget] using budget_mono hl hg (Nat.zero_le r)

theorem root_bound (safe : Safe Λ γ a g) : budget Λ γ g ≤ 1/2^a := by
  apply safe.cap.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right a 4)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ safe.one))

theorem Safe.small (safe : Safe Λ γ a g) (hr : r ≤ g) :
    budget Λ γ r ≤ 1/(16*Λ^4) := by
  apply ((budget_mono safe.one safe.nonneg hr).trans safe.cap).trans
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right ((show (16:ℝ) = 2^4 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))) (by positivity)

/-- The computed Schur complement stays inside the next level's window. -/
theorem perturbation (safe : Safe Λ γ a g) (hr : r ≤ g) (h₁ : e₁ ≤ budget Λ γ r) :
    Λ^2*e₁ + γ ≤ 1/(2*Λ) := by
  have cap := safe.small hr
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  calc
    _ ≤ Λ^2 * (1/(16*Λ^4)) + 1/(16*Λ^4) := add_le_add
      (mul_le_mul_of_nonneg_left (h₁.trans cap) (sq_nonneg _))
      ((leaf_bound safe.one safe.nonneg _).trans cap)
    _ = (Λ^2 + 1)/(16*Λ^4) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_right₀ safe.one (show 3 ≤ 4 by decide),
        pow_le_pow_right₀ safe.one (show 1 ≤ 4 by decide),show 0 ≤ Λ^4 by positivity]

/-- Both approximate diagonal blocks stay below 2Λ, including the error
from inverting the perturbed matrix in the second recursive call. -/
theorem factor_bounds (safe : Safe Λ γ a g) (hr : r ≤ g)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    e₁ ≤ Λ ∧ e₂ + Λ^2*(Λ^2*e₁+γ) ≤ Λ := by
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  have small : budget Λ γ r ≤ 1/16 := by
    apply (safe.small hr).trans
    exact one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ safe.one))
  have hpert := mul_le_mul_of_nonneg_left (perturbation safe hr h₁) (sq_nonneg Λ)
  rw [show Λ^2*(1/(2*Λ)) = Λ/2 by field_simp] at hpert
  constructor <;> linarith only [small,h₁,h₂,hpert,safe.one]

/-- Collect the changes to the three factors, plus the final rounding.
All coefficients are bounded by 64Λ⁸. -/
theorem merge_error (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (n₁ : 0 ≤ e₁) (n₂ : 0 ≤ e₂) :
    12*Λ^4*e₁ + 9*Λ^4*(e₁+e₂+Λ^2*(Λ^2*e₁+γ)) + γ ≤ K Λ*(e₁+e₂+γ) := by
  have a : Λ^4 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have b : Λ^6 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have c : 1 ≤ Λ^8 := one_le_pow₀ hl
  have first : 21*Λ^4 + 9*Λ^8 ≤ K Λ := by unfold K; linarith only [a,c]
  have second : 9*Λ^4 ≤ K Λ := by unfold K; linarith only [a,c]
  have round : 9*Λ^6+1 ≤ K Λ := by unfold K; linarith only [b,c]
  linarith only [mul_le_mul_of_nonneg_right first n₁,
    mul_le_mul_of_nonneg_right second n₂,mul_le_mul_of_nonneg_right round hg]

theorem merge_budget (hl : 1 ≤ Λ) (hg : 0 ≤ γ)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    K Λ*(e₁+e₂+γ) ≤ budget Λ γ (r+1) := by
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂)
    (leaf_bound hl hg r)) (show 0 ≤ K Λ by unfold K; positivity)).trans
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

end
end XYSort.Schur

/-! Appendix A.5. One recursive call of the dyadic inversion algorithm. -/
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ}
variable {s Λ : ℝ} {a b d g r : ℕ}

theorem leaf_bound_matrix (b : ℕ) (h : A.PosDef) (hd : Fintype.card ι ≤ d)
    (safe : Safe Λ (gamma d b) a g) (r : ℕ) :
    let Q := roundMatrix b A⁻¹
    Qᵀ = Q ∧ ‖Q - A⁻¹‖ ≤ budget Λ (gamma d b) r := by
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.inv.isHermitian.eq
  exact ⟨roundMatrix_symm b hsym, (roundMatrix_error b A⁻¹ hd hd).trans
    (leaf_bound safe.one safe.nonneg r)⟩

theorem combine_symm (C : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : Uᵀ = U) (hV : Vᵀ = V) : (combine C U V)ᵀ = combine C U V := by
  have hm : (middle U V)ᵀ = middle U V := by
    simp [middle, fromBlocks_transpose, hU, hV]
  rw [combine, transpose_mul, transpose_mul, transpose_transpose, hm, Matrix.mul_assoc]

/-- If each child is correct in the next spectral window, the parent is
correct in its own window. The second guarantee is applied to the rounded
input actually passed to that call. -/
theorem step_bound (hX : (X A C J).PosDef) (hn : ‖X A C J‖ ≤ s)
    (hi : ‖(X A C J)⁻¹‖ ≤ s) (hs : 1 ≤ s) (hl : 2*s ≤ Λ)
    (hd : Fintype.card (ι ⊕ κ) ≤ d) (safe : Safe Λ (gamma d b) a g) (hr : r+1 ≤ g)
    (solve₁ : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (h₁ : ∀ W : Matrix ι ι ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₁ W)ᵀ = solve₁ W ∧ ‖solve₁ W - W⁻¹‖ ≤ budget Λ (gamma d b) r)
    (solve₂ : Matrix κ κ ℝ → Matrix κ κ ℝ)
    (h₂ : ∀ W : Matrix κ κ ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₂ W)ᵀ = solve₂ W ∧ ‖solve₂ W - W⁻¹‖ ≤ budget Λ (gamma d b) r) :
    let Q := step b A C J solve₁ solve₂
    Qᵀ = Q ∧ ‖Q - (X A C J)⁻¹‖ ≤ budget Λ (gamma d b) (r+1) := by
  let U := solve₁ A
  let W := roundMatrix b (Y C J U)
  let V := solve₂ W
  have sle : s ≤ 2*s := by linarith
  have sl := sle.trans hl
  have hr' : r ≤ g := Nat.le_of_succ_le hr
  have hk : Fintype.card κ ≤ d := (Fintype.card_le_of_injective
    (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective).trans hd
  obtain ⟨pa, py, na, ia, ny, iy, nc⟩ := recursive_bounds hX hn hi
  obtain ⟨su, eu⟩ := h₁ A pa (na.trans sle) (ia.trans sle)
  have sj : Jᵀ = J := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_J hX).isHermitian.eq
  obtain ⟨sw, ew⟩ := rounded_input b hk sj su (nc.trans sl) eu
  obtain ⟨pw, nw, iw⟩ := perturb_bounds hs hl py ny iy sw
    (ew.trans (perturbation safe hr' le_rfl))
  obtain ⟨sv, ev⟩ := h₂ W pw nw iw
  have ev' := second_error py pw (iy.trans sl) (iw.trans hl) ew ev
  obtain ⟨s₁, s₂⟩ := factor_bounds safe hr' le_rfl le_rfl
  have err := combine_error safe.one (ia.trans sl) (iy.trans sl) (nc.trans sl) eu ev' s₁ s₂
  have bp := safe.nonneg.trans (leaf_bound safe.one safe.nonneg r)
  have tot := (merge_error safe.one safe.nonneg bp bp).trans
    (merge_budget safe.one safe.nonneg le_rfl le_rfl)
  refine ⟨roundMatrix_symm b (combine_symm C su sv), ?_⟩
  change ‖roundMatrix b (combine C U V) - (X A C J)⁻¹‖ ≤ _
  rw [inverse_formula hX, ← sub_add_sub_cancel _ (combine C U V), add_comm]
  exact (norm_add_le _ _).trans ((add_le_add err (roundMatrix_error b _ hd hd)).trans tot)

end XYSort.Schur

/-! Claim A.1. The actual recursive algorithm on finite square matrices.
Only scalar reciprocals occur, even in the base case. -/
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem halves_card (n : ℕ) : Fintype.card (Halves n) = n :=
  (Fintype.card_congr (splitIndex n)).symm.trans (Fintype.card_fin _)

theorem scalar_eq (b : ℕ) {n : ℕ} (hn : n ≤ 1) (M : Square n) :
    scalar b M = roundMatrix b M⁻¹ := by
  let : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
  rw [inv_subsingleton]
  simp only [Ring.inverse_eq_inv,scalar]

theorem split_symm {ι κ : Type} {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (h : M.PosDef) :
    X M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ = M := by
  have sym : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have eq : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
    ext i j
    exact congrArg (fun N => N (Sum.inr i) (Sum.inl j)) sym
  rw [X,eq,fromBlocks_toBlocks]

theorem recurse_dyadic (b r n : ℕ) (M : Square n) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ,
      ∀ i j, recurse b r n M i j = (Z i j:ℝ)/2^b := by
  cases r with
  | zero => exact roundMatrix_dyadic _ _
  | succ r =>
    rw [recurse]
    split
    · exact roundMatrix_dyadic _ _
    · let e := splitIndex n
      let W := reindex e e M
      let U := recurse b r (n/2) W.toBlocks₁₁
      let V := recurse b r (n-n/2) (roundMatrix b (Y W.toBlocks₁₂ W.toBlocks₂₂ U))
      obtain ⟨Z,hZ⟩ := roundMatrix_dyadic b (combine W.toBlocks₁₂ U V)
      exact ⟨reindex e.symm e.symm Z,fun i j => hZ (e i) (e j)⟩

end
end XYSort.Schur

/-! Appendix A.5. Simultaneous permutations of rows and columns preserve
positive definiteness and the Euclidean operator norm. -/
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J : Type} (e : I ≃ J) (X : Matrix I I ℝ)

theorem reindex_pos (h : X.PosDef) : (Matrix.reindex e e X).PosDef :=
  h.submatrix e.symm.injective

theorem reindex_back_symm (Y : Matrix J J ℝ) (h : Yᵀ = Y) :
    (Matrix.reindex e.symm e.symm Y)ᵀ = Matrix.reindex e.symm e.symm Y :=
  Matrix.IsSymm.reindex h e.symm

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem reindex_inv : (Matrix.reindex e e X)⁻¹ = Matrix.reindex e e X⁻¹ :=
  Matrix.inv_reindex e e X

omit [DecidableEq I] [DecidableEq J] in
private theorem norm_perm (x : J → ℝ) :
    ‖(WithLp.toLp 2 (x ∘ e) : EuclideanSpace ℝ I)‖ =
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e (fun j => ‖x j‖^2)

private theorem reindex_le : ‖Matrix.reindex e e X‖ ≤ ‖X‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  change ‖(WithLp.toLp 2 (Matrix.reindex e e X *ᵥ x.ofLp) : EuclideanSpace ℝ J)‖ ≤ ‖X‖ * ‖x‖
  rw [reindex_apply,submatrix_mulVec_equiv,Equiv.symm_symm,norm_perm e.symm]
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (x.ofLp ∘ e)
  have hy : ‖y‖ = ‖x‖ := norm_perm e x.ofLp
  exact (Matrix.l2_opNorm_mulVec X y).trans_eq (congrArg (‖X‖ * ·) hy)

theorem reindex_norm : ‖Matrix.reindex e e X‖ = ‖X‖ := by
  refine le_antisymm (reindex_le e X) ?_
  have h := reindex_le e.symm (Matrix.reindex e e X)
  rwa [← Matrix.reindex_symm,Equiv.symm_apply_apply] at h

/-- Transporting an approximate inverse back to the original index type
does not change its error. -/
theorem reindex_error (Y : Matrix J J ℝ) :
    ‖Matrix.reindex e.symm e.symm Y - X⁻¹‖ = ‖Y - (Matrix.reindex e e X)⁻¹‖ := by
  rw [← reindex_norm e (Matrix.reindex e.symm e.symm Y - X⁻¹),reindex_inv]
  change ‖reindexLinearEquiv ℝ ℝ e e (Matrix.reindex e.symm e.symm Y - X⁻¹)‖ = _
  rw [map_sub,coe_reindexLinearEquiv,
    ← Matrix.reindex_symm,Equiv.apply_symm_apply]

end XYSort.Schur

namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {a b d g h n r : ℕ} {Λ s : ℝ}

/-- Induction invariant of Claim A.1. The spectral bound doubles on
descent. The error budget grows by a factor 3K on ascent. -/
theorem recurse_bound (safe : Safe Λ (gamma d b) a g)
    (hr : r ≤ g) (hd : n ≤ d) (size : n ≤ 2^r) (hs : 1 ≤ s)
    (room : (2:ℝ)^r*s ≤ Λ) (M : Square n) (pd : M.PosDef)
    (norm : ‖M‖ ≤ s) (inv : ‖M⁻¹‖ ≤ s) :
    let Q := recurse b r n M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ budget Λ (gamma d b) r := by
  induction r generalizing n s with
  | zero =>
    have hn : n ≤ 1 := size
    rw [recurse,scalar_eq b hn]
    exact leaf_bound_matrix b pd (by simpa using hd) safe 0
  | succ r ih =>
    rw [recurse]
    split
    · rename_i hn
      rw [scalar_eq b hn]
      exact leaf_bound_matrix b pd (by simpa using hd) safe (r+1)
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    have pdW : W.PosDef := reindex_pos e M pd
    have eq : X A C J = W := split_symm pdW
    have pn : (X A C J).PosDef := eq.symm ▸ pdW
    have nn : ‖X A C J‖ ≤ s := by rw [eq]; exact (reindex_norm e M).trans_le norm
    have ni : ‖(X A C J)⁻¹‖ ≤ s := by
      rw [eq]
      unfold W
      rw [reindex_inv,reindex_norm]
      exact inv
    have two : (2:ℝ) ≤ 2^(r+1) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r+1 by omega)
    have hl : 2*s ≤ Λ := (mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ s)).trans room
    have room' : (2:ℝ)^r*(2*s) ≤ Λ := by rwa [← mul_assoc,← pow_succ]
    have hcard : Fintype.card (Halves n) ≤ d := (halves_card n).trans_le hd
    rw [pow_succ] at size
    have first := ih (n:=n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    have second := ih (n:=n-n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    let Q := step b A C J (recurse b r (n/2)) (recurse b r (n-n/2))
    obtain ⟨sym,err⟩ := step_bound pn nn ni hs hl hcard safe hr
      (recurse b r (n/2)) first (recurse b r (n-n/2)) second
    rw [eq] at err
    exact ⟨reindex_back_symm e Q sym,(reindex_error e M Q).trans_le err⟩

/-- Numerical conclusion of Claim A.1 with no assumption about intermediate
matrices. The recursion only uses scalar reciprocals at leaves, exact block
operations at interior nodes and rounding to one common grid. -/
theorem solve_bound (a h input : ℕ) (M : Square d) (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let Q := solve a h input M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a := by
  have safe := dyadic_safe d a h input
  have room : (2:ℝ)^(depth d) * 2^h ≤ scale h (depth d) := by
    rw [← pow_add,scale]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sym,err⟩ := recurse_bound safe le_rfl le_rfl (Nat.le_pow_clog (by decide) _)
    (one_le_pow₀ (by norm_num)) room M pd norm inv
  exact ⟨sym,err.trans (root_bound safe)⟩

end
end XYSort.Schur

open Matrix XYSort.Schur
open scoped Matrix.Norms.L2Operator

/-- The solver returns an explicitly dyadic symmetric approximation. The
chosen fractional precision exceeds that of the input and costs at most
a quadratic logarithmic factor in the matrix order. -/
theorem solution {d : ℕ} (a h input : ℕ) (M : Square d) (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let b := dyadicBits d a h input
    let Q := solve a h input M
    input ≤ b ∧ b ≤ input + 16*(a+h+1)*(depth d+1)^2 ∧
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a ∧
    ∃ Z : Matrix (Fin d) (Fin d) ℤ, ∀ i j, Q i j = (Z i j:ℝ)/2^b := by
  obtain ⟨lo,hi⟩ := dyadic_size d a h input
  obtain ⟨sym,err⟩ := solve_bound a h input M pd norm inv
  exact ⟨lo,hi,sym,err,recurse_dyadic _ _ _ M⟩
