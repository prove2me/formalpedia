-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.Infra.joint_acceptance_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:09.304056+00:00
-- url     : https://prove2.me/submissions/06a07474-4997-4b51-b9ed-4596a2ef1faa

import Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
set_option autoImplicit false
open scoped ComplexOrder MatrixOrder Kronecker

namespace InvariantMoneySecurity.Decomposition.LA2
open InvariantMoneySecurity.Decomposition Matrix

variable {n : ℕ} (D : FiniteScheme n)

theorem LA2_move_conjT (j : Fin D.moveCount) :
    (D.moveOperator j)ᴴ = D.moveOperator (D.inverseIndex j) := by
  ext y x
  simp only [conjTranspose_apply, FiniteScheme.moveOperator, D.inverse_eq]
  by_cases hy : y ∈ D.ground <;> by_cases hx : x ∈ D.ground
  · simp only [hy, hx, dite_true]
    have : (D.move j ⟨y, hy⟩).val = x ↔ ((D.move j).symm ⟨x, hx⟩).val = y := by
      constructor
      · intro h; rw [← Subtype.ext_iff.mpr (show (D.move j ⟨y, hy⟩).val = (⟨x, hx⟩ : D.Object).val from h)]
        simp
      · intro h
        have h2 : (D.move j).symm ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext h
        rw [← h2]; simp
    by_cases h : (D.move j ⟨y, hy⟩).val = x
    · simp [h, this.mp h]
    · have h' : ¬ ((D.move j).symm ⟨x, hx⟩).val = y := fun e => h (this.mpr e)
      simp [h, h']
  · simp only [hy, hx, dite_true, dite_false]
    have : ¬ (D.move j ⟨y, hy⟩).val = x := fun e => hx (e ▸ (D.move j ⟨y, hy⟩).2)
    simp [this]
  · simp only [hy, hx, dite_true, dite_false]
    have : ¬ ((D.move j).symm ⟨x, hx⟩).val = y := fun e => hy (e ▸ ((D.move j).symm ⟨x, hx⟩).2)
    simp [this]
  · simp [hy, hx]

theorem LA2_ground_herm : (D.groundProjector)ᴴ = D.groundProjector := by
  unfold FiniteScheme.groundProjector
  rw [diagonal_conjTranspose]; congr 1; funext x; split_ifs <;> simp_all

theorem LA2_serial_herm (p : Bits D.serialBits) : (D.serialProjector p)ᴴ = D.serialProjector p := by
  unfold FiniteScheme.serialProjector
  rw [diagonal_conjTranspose]; congr 1; funext x; split_ifs <;> simp_all

theorem LA2_walk_herm : (D.walk)ᴴ = D.walk := by
  unfold FiniteScheme.walk
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_sum, LA2_ground_herm]
  simp_rw [LA2_move_conjT]
  rw [Equiv.sum_comp D.inverseIndex (fun j => D.moveOperator j)]
  simp

/-- Euclidean norm of a vector. -/
noncomputable def LA2_N {α : Type} [Fintype α] (v : α → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖

theorem LA2_N_sq {α : Type} [Fintype α] (v : α → ℂ) : LA2_N v ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  unfold LA2_N; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]

theorem LA2_N_nonneg {α : Type} [Fintype α] (v : α → ℂ) : 0 ≤ LA2_N v := norm_nonneg _

theorem LA2_N_add {α : Type} [Fintype α] (v w : α → ℂ) : LA2_N (v + w) ≤ LA2_N v + LA2_N w := by
  unfold LA2_N; rw [WithLp.toLp_add]; exact norm_add_le _ _

theorem LA2_N_smul {α : Type} [Fintype α] (c : ℂ) (v : α → ℂ) : LA2_N (c • v) = ‖c‖ * LA2_N v := by
  unfold LA2_N; rw [WithLp.toLp_smul]; exact norm_smul _ _

theorem LA2_N_sum {α ι : Type} [Fintype α] (s : Finset ι) (v : ι → α → ℂ) :
    LA2_N (∑ j ∈ s, v j) ≤ ∑ j ∈ s, LA2_N (v j) := by
  unfold LA2_N; rw [WithLp.toLp_sum]; exact norm_sum_le _ _

theorem LA2_N_le_of_sq {α β : Type} [Fintype α] [Fintype β] (v : α → ℂ) (w : β → ℂ)
    (h : ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ‖w x‖ ^ 2) : LA2_N v ≤ LA2_N w := by
  rw [← LA2_N_sq, ← LA2_N_sq] at h
  exact (pow_le_pow_iff_left₀ (LA2_N_nonneg v) (LA2_N_nonneg w) two_ne_zero).mp h

theorem LA2_diag01 {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (v : α → ℂ) : LA2_N (diagonal (fun x => if P x then (1 : ℂ) else 0) *ᵥ v) ≤ LA2_N v := by
  apply LA2_N_le_of_sq
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mulVec_diagonal]
  split_ifs <;> simp

theorem LA2_ground_contr (v : Bits n → ℂ) : LA2_N (D.groundProjector *ᵥ v) ≤ LA2_N v := by
  unfold FiniteScheme.groundProjector; exact LA2_diag01 _ v

theorem LA2_serial_contr (p : Bits D.serialBits) (v : Bits n → ℂ) :
    LA2_N (D.serialProjector p *ᵥ v) ≤ LA2_N v := by
  unfold FiniteScheme.serialProjector; exact LA2_diag01 _ v

theorem LA2_move_mulVec (j : Fin D.moveCount) (v : Bits n → ℂ) (y : Bits n) :
    (D.moveOperator j *ᵥ v) y =
      if hy : y ∈ D.ground then v ((D.move j).symm ⟨y, hy⟩).val else 0 := by
  rw [mulVec, dotProduct]
  split_ifs with hy
  · rw [Finset.sum_eq_single ((D.move j).symm ⟨y, hy⟩).val]
    · simp [FiniteScheme.moveOperator]
    · intro x _ hx
      simp only [FiniteScheme.moveOperator]
      split_ifs with h1 h2
      · exfalso; apply hx
        have : D.move j ⟨x, h1⟩ = ⟨y, hy⟩ := Subtype.ext h2
        rw [← this]; simp
      · simp
      · simp
    · simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    simp only [FiniteScheme.moveOperator]
    split_ifs with h1 h2
    · exact absurd (h2 ▸ (D.move j ⟨x, h1⟩).2) hy
    · simp
    · simp

theorem LA2_sum_obj (F : Bits n → ℝ) (hF : ∀ y, y ∉ D.ground → F y = 0) :
    ∑ y, F y = ∑ y : D.Object, F y.val := by
  have h1 : ∑ y ∈ D.ground, F y = ∑ y, F y :=
    Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => hF y hy)
  rw [← h1]
  exact (Finset.sum_coe_sort D.ground F).symm

theorem LA2_sum_obj_le (F : Bits n → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y : D.Object, F y.val ≤ ∑ y, F y := by
  calc ∑ y : D.Object, F y.val = ∑ y ∈ D.ground, F y := Finset.sum_coe_sort D.ground F
    _ ≤ ∑ y, F y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => hF y)

theorem LA2_move_contr (j : Fin D.moveCount) (v : Bits n → ℂ) :
    LA2_N (D.moveOperator j *ᵥ v) ≤ LA2_N v := by
  apply LA2_N_le_of_sq
  simp_rw [LA2_move_mulVec]
  rw [LA2_sum_obj D _ (fun y hy => by simp [hy])]
  simp only [Subtype.coe_eta, dif_pos (Subtype.prop _)]
  rw [Equiv.sum_comp (D.move j).symm (fun y : D.Object => ‖v y.val‖ ^ 2)]
  exact LA2_sum_obj_le D (fun y => ‖v y‖ ^ 2) (fun y => by positivity)

theorem LA2_walk_contr (v : Bits n → ℂ) : LA2_N (D.walk *ᵥ v) ≤ LA2_N v := by
  unfold FiniteScheme.walk
  rw [smul_mulVec, add_mulVec, smul_mulVec, sum_mulVec]
  have hm : (0 : ℝ) < D.moveCount := by exact_mod_cast D.moves_nonempty
  calc LA2_N ((1 / 2 : ℂ) • (D.groundProjector *ᵥ v +
        (D.moveCount : ℂ)⁻¹ • ∑ j, D.moveOperator j *ᵥ v))
      = (1/2) * LA2_N (D.groundProjector *ᵥ v +
        (D.moveCount : ℂ)⁻¹ • ∑ j, D.moveOperator j *ᵥ v) := by
        rw [LA2_N_smul]; norm_num
    _ ≤ (1/2) * (LA2_N v + (D.moveCount : ℝ)⁻¹ * ∑ j : Fin D.moveCount, LA2_N v) := by
        gcongr
        refine (LA2_N_add _ _).trans (add_le_add (LA2_ground_contr D v) ?_)
        rw [LA2_N_smul]
        have : ‖((D.moveCount : ℂ)⁻¹)‖ = (D.moveCount : ℝ)⁻¹ := by
          rw [norm_inv]; simp
        rw [this]
        gcongr
        exact (LA2_N_sum _ _).trans (Finset.sum_le_sum fun j _ => LA2_move_contr D j v)
    _ = LA2_N v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

theorem LA2_walk_pow_contr (r : ℕ) (v : Bits n → ℂ) : LA2_N ((D.walk ^ r) *ᵥ v) ≤ LA2_N v := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mulVec_mulVec]
    exact (ih _).trans (LA2_walk_contr D v)

theorem LA2_effect_eq (p : Bits D.serialBits) (r : ℕ) :
    D.verifyEffect p r = (D.walk ^ r * D.serialProjector p)ᴴ * (D.walk ^ r * D.serialProjector p) := by
  unfold FiniteScheme.verifyEffect
  rw [conjTranspose_mul, conjTranspose_pow, LA2_walk_herm, LA2_serial_herm, two_mul, pow_add]
  simp only [Matrix.mul_assoc]

theorem LA2_effect_psd (p : Bits D.serialBits) (r : ℕ) : (D.verifyEffect p r).PosSemidef := by
  rw [LA2_effect_eq]; exact posSemidef_conjTranspose_mul_self _

theorem LA2_dot_self {α : Type} [Fintype α] (v : α → ℂ) :
    star v ⬝ᵥ v = ((LA2_N v ^ 2 : ℝ) : ℂ) := by
  rw [LA2_N_sq, dotProduct]; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.conj_mul']

theorem LA2_one_sub_effect_psd (p : Bits D.serialBits) (r : ℕ) :
    (1 - D.verifyEffect p r).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (isHermitian_one).sub (LA2_effect_psd D p r).1
  · set K := D.walk ^ r * D.serialProjector p
    rw [LA2_effect_eq, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_mulVec, ← star_mulVec, LA2_dot_self, LA2_dot_self, ← Complex.ofReal_sub,
      Complex.zero_le_real, sub_nonneg]
    have h1 : LA2_N (K *ᵥ x) ≤ LA2_N x := by
      simp only [K, ← mulVec_mulVec]
      exact (LA2_walk_pow_contr D r _).trans (LA2_serial_contr D p x)
    gcongr
    exact LA2_N_nonneg _

theorem LA2_trace_mul_nonneg {α : Type} [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same X).trace_nonneg

theorem LA2_left_append {a b : ℕ} (x : Bits a) (y : Bits b) : leftBits (appendBits x y) = x := by
  funext j; simp [leftBits, appendBits]

theorem LA2_right_append {a b : ℕ} (x : Bits a) (y : Bits b) : rightBits (appendBits x y) = y := by
  funext j; simp [rightBits, appendBits]

theorem LA2_append_split {a b : ℕ} (X : Bits (a + b)) : appendBits (leftBits X) (rightBits X) = X := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp [leftBits, rightBits, appendBits]

/-- Splitting a register of width `a + b`. -/
def LA2_e (a b : ℕ) : Bits a × Bits b ≃ Bits (a + b) where
  toFun q := appendBits q.1 q.2
  invFun X := (leftBits X, rightBits X)
  left_inv q := by simp [LA2_left_append, LA2_right_append]
  right_inv X := LA2_append_split X

theorem LA2_trace_reindex {a b : ℕ} (M : Matrix (Bits a × Bits b) (Bits a × Bits b) ℂ)
    (ρ : Matrix (Bits (a + b)) (Bits (a + b)) ℂ) :
    (M.submatrix (LA2_e a b).symm (LA2_e a b).symm * ρ).trace =
      (M * ρ.submatrix (LA2_e a b) (LA2_e a b)).trace := by
  simp only [trace, diag, mul_apply, submatrix_apply]
  rw [← Equiv.sum_comp (LA2_e a b)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp (LA2_e a b)]
  simp

theorem LA2_joint_eq (p : Bits D.serialBits) (r : ℕ) (ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ) :
    D.jointAcceptance p r ρ =
      ((D.verifyEffect p r ⊗ₖ D.verifyEffect p r) * ρ.submatrix (LA2_e n n) (LA2_e n n)).trace.re := by
  rw [← LA2_trace_reindex]
  rfl

theorem LA2_marg_eq (E : Matrix (Bits n) (Bits n) ℂ) (ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ) :
    (E * firstMarginal ρ).trace =
      ((E ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * ρ.submatrix (LA2_e n n) (LA2_e n n)).trace := by
  simp only [trace, diag, mul_apply, firstMarginal, submatrix_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  rfl

theorem LA2_trace_im {α : Type} [Fintype α] {A B : Matrix α α ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

theorem LA2_main (p : Bits D.serialBits) (r : ℕ) :
    (∀ ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ, ρ.PosSemidef →
      0 ≤ D.jointAcceptance p r ρ ∧
      D.jointAcceptance p r ρ ≤ D.acceptance p r (firstMarginal ρ)) ∧
    (∀ σ τ : Matrix (Bits n) (Bits n) ℂ, σ.IsHermitian → τ.IsHermitian →
      D.jointAcceptance p r (kronSplit σ τ) = D.acceptance p r σ * D.acceptance p r τ) := by
  set E := D.verifyEffect p r with hE
  have hEpsd : E.PosSemidef := LA2_effect_psd D p r
  have h1E : (1 - E).PosSemidef := LA2_one_sub_effect_psd D p r
  refine ⟨fun ρ hρ => ?_, fun σ τ hσ hτ => ?_⟩
  · have hρ' : (ρ.submatrix (LA2_e n n) (LA2_e n n)).PosSemidef := hρ.submatrix _
    refine ⟨?_, ?_⟩
    · rw [LA2_joint_eq]
      exact (Complex.le_def.mp (LA2_trace_mul_nonneg (hEpsd.kronecker hEpsd) hρ')).1
    · rw [LA2_joint_eq]
      unfold FiniteScheme.acceptance born
      rw [LA2_marg_eq]
      have hk : E ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ) = E ⊗ₖ E + E ⊗ₖ (1 - E) := by
        ext a b; simp [kroneckerMap_apply, mul_sub]
      rw [hk, add_mul, trace_add, Complex.add_re]
      have := (Complex.le_def.mp (LA2_trace_mul_nonneg (hEpsd.kronecker h1E) hρ')).1
      simp only [Complex.zero_re] at this
      linarith
  · rw [LA2_joint_eq]
    have hks : (kronSplit σ τ).submatrix (LA2_e n n) (LA2_e n n) = σ ⊗ₖ τ := by
      ext a b; simp [kronSplit, LA2_e, LA2_left_append, LA2_right_append, kroneckerMap_apply]
    rw [hks, ← mul_kronecker_mul, trace_kronecker, Complex.mul_re,
      LA2_trace_im hEpsd.1 hσ, LA2_trace_im hEpsd.1 hτ, mul_zero, sub_zero]
    rfl

end InvariantMoneySecurity.Decomposition.LA2

open InvariantMoneySecurity.Decomposition in
theorem solution {n : ℕ} (D : FiniteScheme n) (p : Bits D.serialBits) (r : ℕ) :
    (∀ ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ, ρ.PosSemidef →
      0 ≤ D.jointAcceptance p r ρ ∧
      D.jointAcceptance p r ρ ≤ D.acceptance p r (firstMarginal ρ)) ∧
    (∀ σ τ : Matrix (Bits n) (Bits n) ℂ, σ.IsHermitian → τ.IsHermitian →
      D.jointAcceptance p r (kronSplit σ τ) = D.acceptance p r σ * D.acceptance p r τ) :=
  InvariantMoneySecurity.Decomposition.LA2.LA2_main D p r
