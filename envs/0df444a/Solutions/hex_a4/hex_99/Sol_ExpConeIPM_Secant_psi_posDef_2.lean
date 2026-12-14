-- Prove2me | solution 2 for ExpConeIPM.Secant.psi_posDef
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:14:27.127162+00:00
-- url     : https://prove2.me/submissions/19d497ff-fe76-4402-8d32-d2bece42e203

import Mathlib
import Definitions.hex_b0.hex_22.Def_ExpConeIPM_Secant_Recursion

namespace P2M_ECIPM

open Matrix ExpConeIPM.Secant

variable {n p : ℕ}

noncomputable abbrev A (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (Ys Y₀ S₀ k)ᵀ * Ss Y₀ S₀ k

theorem mulVec_unitVec (M : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    M *ᵥ unitVec j = fun i => M i j := by
  ext i; simp [unitVec, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem colInner_eq (Y S : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    colInner Y S j = (Yᵀ * S) j j := by
  simp [colInner, mulVec_unitVec, Matrix.mul_apply, dotProduct]

theorem step_fst_apply (j : Fin p) (Y S : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (a : Fin p) :
    (step j Y S).1 i a
      = Y i a - ((Real.sqrt (colInner Y S j))⁻¹ ^ 2 * (Yᵀ * S) j a) * Y i j := by
  simp only [step, mulVec_unitVec, Matrix.sub_apply, Matrix.mul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, transpose_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

theorem step_snd_apply (j : Fin p) (Y S : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (b : Fin p) :
    (step j Y S).2 i b
      = S i b - ((Real.sqrt (colInner Y S j))⁻¹ ^ 2 * (Yᵀ * S) b j) * S i j := by
  simp only [step, mulVec_unitVec, Matrix.sub_apply, Matrix.mul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, transpose_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

theorem pair_succ (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p) :
    pair Y₀ S₀ (k + 1) = step ⟨k, hk⟩ (Ys Y₀ S₀ k) (Ss Y₀ S₀ k) := by
  rw [pair, dif_pos hk]; rfl

theorem Ys_succ (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p) (i : Fin n) (a : Fin p) :
    Ys Y₀ S₀ (k + 1) i a = Ys Y₀ S₀ k i a
      - ((Real.sqrt (colInner (Ys Y₀ S₀ k) (Ss Y₀ S₀ k) ⟨k, hk⟩))⁻¹ ^ 2
          * A Y₀ S₀ k ⟨k, hk⟩ a) * Ys Y₀ S₀ k i ⟨k, hk⟩ := by
  show (pair Y₀ S₀ (k + 1)).1 i a = _
  rw [pair_succ Y₀ S₀ k hk, step_fst_apply]

theorem Ss_succ (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p) (i : Fin n) (b : Fin p) :
    Ss Y₀ S₀ (k + 1) i b = Ss Y₀ S₀ k i b
      - ((Real.sqrt (colInner (Ys Y₀ S₀ k) (Ss Y₀ S₀ k) ⟨k, hk⟩))⁻¹ ^ 2
          * A Y₀ S₀ k b ⟨k, hk⟩) * Ss Y₀ S₀ k i ⟨k, hk⟩ := by
  show (pair Y₀ S₀ (k + 1)).2 i b = _
  rw [pair_succ Y₀ S₀ k hk, step_snd_apply]

theorem csq (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p)
    (hd : 0 < A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩) :
    (Real.sqrt (colInner (Ys Y₀ S₀ k) (Ss Y₀ S₀ k) ⟨k, hk⟩))⁻¹ ^ 2
      = (A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ := by
  rw [colInner_eq, inv_pow, Real.sq_sqrt hd.le]

theorem prod_expand (Y S Y' S' : Matrix (Fin n) (Fin p) ℝ) (α β : ℝ) (j a b : Fin p)
    (hY : ∀ i, Y' i a = Y i a - α * Y i j) (hS : ∀ i, S' i b = S i b - β * S i j) :
    (Y'ᵀ * S') a b = (Yᵀ * S) a b - β * (Yᵀ * S) a j - α * (Yᵀ * S) j b
      + α * β * (Yᵀ * S) j j := by
  simp only [Matrix.mul_apply, transpose_apply, hY, hS]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem A_succ (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p)
    (hsym : ∀ a b, A Y₀ S₀ k a b = A Y₀ S₀ k b a)
    (hd : 0 < A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩) (a b : Fin p) :
    A Y₀ S₀ (k + 1) a b = A Y₀ S₀ k a b
      - (A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ * A Y₀ S₀ k ⟨k, hk⟩ a * A Y₀ S₀ k ⟨k, hk⟩ b := by
  have hc := csq Y₀ S₀ k hk hd
  have expand := prod_expand (Ys Y₀ S₀ k) (Ss Y₀ S₀ k) (Ys Y₀ S₀ (k + 1)) (Ss Y₀ S₀ (k + 1))
    _ _ ⟨k, hk⟩ a b (Ys_succ Y₀ S₀ k hk · a) (Ss_succ Y₀ S₀ k hk · b)
  show ((Ys Y₀ S₀ (k + 1))ᵀ * Ss Y₀ S₀ (k + 1)) a b = _
  rw [expand]
  simp only [hc]
  change A Y₀ S₀ k a b - (A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ * A Y₀ S₀ k b ⟨k, hk⟩ * A Y₀ S₀ k a ⟨k, hk⟩
      - (A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ * A Y₀ S₀ k ⟨k, hk⟩ a * A Y₀ S₀ k ⟨k, hk⟩ b
      + (A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ * A Y₀ S₀ k ⟨k, hk⟩ a
        * ((A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩)⁻¹ * A Y₀ S₀ k b ⟨k, hk⟩) * A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩ = _
  rw [hsym a ⟨k, hk⟩, hsym b ⟨k, hk⟩]
  have hne : A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0 := hd.ne'
  field_simp
  ring

def Inv (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : Prop :=
  (∀ a b, A Y₀ S₀ k a b = A Y₀ S₀ k b a) ∧
  (∀ a b : Fin p, a.val < k → A Y₀ S₀ k a b = 0) ∧
  (∀ x : Fin p → ℝ, (∀ a : Fin p, a.val < k → x a = 0) → x ≠ 0 → 0 < x ⬝ᵥ (A Y₀ S₀ k *ᵥ x))

theorem inv_zero (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef) : Inv Y₀ S₀ 0 := by
  have hA : A Y₀ S₀ 0 = Y₀ᵀ * S₀ := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    have h := congrFun (congrFun hPD.1 b) a
    rw [hA]
    simpa [conjTranspose_apply] using h
  · intro a b ha; exact absurd ha (Nat.not_lt_zero _)
  · intro x _ hx
    rw [hA]
    have := hPD.dotProduct_mulVec_pos hx
    simpa using this

theorem d_pos_of_inv (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p)
    (h : Inv Y₀ S₀ k) : 0 < A Y₀ S₀ k ⟨k, hk⟩ ⟨k, hk⟩ := by
  have hx : (∀ a : Fin p, a.val < k → (Pi.single (⟨k, hk⟩ : Fin p) 1 : Fin p → ℝ) a = 0) := by
    intro a ha
    have : a ≠ ⟨k, hk⟩ := fun h' => by rw [h'] at ha; exact lt_irrefl _ ha
    simp [Pi.single_apply, this]
  have hne : (Pi.single (⟨k, hk⟩ : Fin p) 1 : Fin p → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨k, hk⟩
    simp at this
  have := h.2.2 _ hx hne
  simpa [mulVec_single_one, single_one_dotProduct, Matrix.col_apply] using this

theorem inv_succ (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (hk : k < p)
    (h : Inv Y₀ S₀ k) : Inv Y₀ S₀ (k + 1) := by
  obtain ⟨hsym, hrow, hpos⟩ := h
  have hd := d_pos_of_inv Y₀ S₀ k hk ⟨hsym, hrow, hpos⟩
  have hS := A_succ Y₀ S₀ k hk hsym hd
  set j : Fin p := ⟨k, hk⟩ with hj
  set D := A Y₀ S₀ k j j with hD
  have hne : D ≠ 0 := hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [hS a b, hS b a, hsym a b]
    ring
  · intro a b ha
    rw [hS a b]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha'
    · rw [hrow a b ha', hsym j a, hrow a j ha']
      ring
    · have : a = j := Fin.ext ha'
      subst this
      field_simp
      ring
  · intro x hx0 hx
    set m := (A Y₀ S₀ k *ᵥ x) j with hm
    set e : Fin p → ℝ := Pi.single j 1 with he
    set y : Fin p → ℝ := x - (m / D) • e with hy
    have hy0 : ∀ a : Fin p, a.val < k → y a = 0 := by
      intro a ha
      have hane : a ≠ j := fun h' => by rw [h'] at ha; exact lt_irrefl _ ha
      simp [hy, he, Pi.single_apply, hane, hx0 a (Nat.lt_succ_of_lt ha)]
    have hyne : y ≠ 0 := by
      intro h0
      apply hx
      funext b
      by_cases hb : b.val < k + 1
      · exact hx0 b hb
      · have hbne : b ≠ j := fun h' => by rw [h'] at hb; exact hb (Nat.lt_succ_self k)
        have := congrFun h0 b
        simpa [hy, he, Pi.single_apply, hbne] using this
    have hposy := hpos y hy0 hyne
    have f1 : e ⬝ᵥ (A Y₀ S₀ k *ᵥ x) = m := by
      rw [he, single_one_dotProduct]
    have f2 : x ⬝ᵥ (A Y₀ S₀ k *ᵥ e) = m := by
      rw [he, mulVec_single_one, hm]
      simp only [dotProduct, mulVec, Matrix.col_apply]
      exact Finset.sum_congr rfl (fun a _ => by rw [hsym a j, mul_comm])
    have f3 : e ⬝ᵥ (A Y₀ S₀ k *ᵥ e) = D := by
      rw [he, mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
    have hyval : y ⬝ᵥ (A Y₀ S₀ k *ᵥ y) = x ⬝ᵥ (A Y₀ S₀ k *ᵥ x) - m ^ 2 / D := by
      rw [hy, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, f1, f2, f3]
      simp only [smul_eq_mul]
      field_simp
      ring
    have hrowv : A Y₀ S₀ (k + 1) *ᵥ x = A Y₀ S₀ k *ᵥ x - (D⁻¹ * m) • (fun a => A Y₀ S₀ k j a) := by
      funext a
      simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hS a]
      rw [hm]
      simp only [mulVec, dotProduct]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    have hxval : x ⬝ᵥ (A Y₀ S₀ (k + 1) *ᵥ x) = x ⬝ᵥ (A Y₀ S₀ k *ᵥ x) - m ^ 2 / D := by
      rw [hrowv, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have : x ⬝ᵥ (fun a => A Y₀ S₀ k j a) = m := by
        rw [hm]; simp only [dotProduct, mulVec]
        exact Finset.sum_congr rfl (fun a _ => by rw [mul_comm])
      rw [this]
      field_simp
    rw [hxval, ← hyval]
    exact hposy

theorem inv_all (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef) :
    ∀ k, k ≤ p → Inv Y₀ S₀ k := by
  intro k
  induction k with
  | zero => intro _; exact inv_zero Y₀ S₀ hPD
  | succ k ih => intro hk; exact inv_succ Y₀ S₀ k hk (ih (Nat.le_of_succ_le hk))

end P2M_ECIPM

namespace P2M_ECIPM

open Matrix ExpConeIPM.Secant

variable {n p : ℕ}

theorem sparse (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef) (k : Fin p) :
    ∀ j : ℕ, (k : ℕ) < j → j ≤ p →
      (∀ i, Ys Y₀ S₀ j i k = 0) ∧ (∀ i, Ss Y₀ S₀ j i k = 0) := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro hkj hjp
    have hj : j < p := hjp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | heq
    · obtain ⟨hY, hS⟩ := ih hlt hj.le
      have hA1 : A Y₀ S₀ j ⟨j, hj⟩ k = 0 := by
        simp only [A, Matrix.mul_apply, transpose_apply, hS, mul_zero, Finset.sum_const_zero]
      have hA2 : A Y₀ S₀ j k ⟨j, hj⟩ = 0 := by
        simp only [A, Matrix.mul_apply, transpose_apply, hY, zero_mul, Finset.sum_const_zero]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [Ys_succ Y₀ S₀ j hj, hY, hA1]; ring
      · rw [Ss_succ Y₀ S₀ j hj, hS, hA2]; ring
    · have hkeq : k = ⟨j, hj⟩ := Fin.ext heq
      have hI := inv_all Y₀ S₀ hPD j hj.le
      have hd := d_pos_of_inv Y₀ S₀ j hj hI
      have hc := csq Y₀ S₀ j hj hd
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [hkeq, Ys_succ Y₀ S₀ j hj, hc, inv_mul_cancel₀ hd.ne']; ring
      · rw [hkeq, Ss_succ Y₀ S₀ j hj, hc, inv_mul_cancel₀ hd.ne']; ring

theorem L_entry (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (j a : Fin p) :
    L Y₀ S₀ a j = (Real.sqrt (d Y₀ S₀ j))⁻¹ * A Y₀ S₀ j a j := by
  simp [L, mulVec_unitVec]

theorem V_entry (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (i : Fin n) :
    V Y₀ S₀ i j = (Real.sqrt (d Y₀ S₀ j))⁻¹ * Ys Y₀ S₀ j i j := by
  simp [V, mulVec_unitVec]

end P2M_ECIPM

open ExpConeIPM ExpConeIPM.Secant

open Matrix

/-- Dahl–Andersen, Math. Program. 194 (2022), §5, proof of Theorem 2, p. 358 (well-definedness of
(25)–(26)). If Y₀ᵀS₀ is symmetric positive definite then, for k = 0, …, p − 1, the principal
submatrix Ψ_k of Y_kᵀS_k on its last p − k rows and columns is positive definite; in particular its
first element d_{k+1} = ⟨Y_k e_{k+1}, S_k e_{k+1}⟩ (here `d Y₀ S₀ ⟨k, hk⟩`) is positive. -/
theorem solution {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef)
    (k : ℕ) (hk : k < p) :
    (Ψ Y₀ S₀ k).PosDef ∧ 0 < d Y₀ S₀ ⟨k, hk⟩ := by
  obtain ⟨hsym, hrow, hpos⟩ := P2M_ECIPM.inv_all Y₀ S₀ hPD k hk.le
  refine ⟨?_, ?_⟩
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext a b
      simp only [Ψ, Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial]
      exact hsym b.1 a.1
    · intro x hx
      let x' : Fin p → ℝ := fun a => if h : k ≤ a.val then x ⟨a, h⟩ else 0
      have hx'0 : ∀ a : Fin p, a.val < k → x' a = 0 := by
        intro a ha
        simp [x', show ¬ k ≤ a.val by omega]
      have hx'ne : x' ≠ 0 := by
        intro h0; apply hx; funext s
        have := congrFun h0 s.1
        simpa [x', s.2] using this
      have hsum : ∀ g : Fin p → ℝ,
          ∑ a, x' a * g a = ∑ s : {j : Fin p // k ≤ j.val}, x s * g s.1 := by
        intro g
        rw [← Fintype.sum_subtype_add_sum_subtype (fun a : Fin p => k ≤ a.val)]
        have h2 : ∑ a : {a : Fin p // ¬ k ≤ a.val}, x' a * g a = 0 :=
          Finset.sum_eq_zero (fun a _ => by simp [x', a.2])
        rw [h2, add_zero]
        exact Finset.sum_congr rfl (fun s _ => by simp [x', s.2])
      have inner : ∀ a : Fin p, (P2M_ECIPM.A Y₀ S₀ k *ᵥ x') a
          = ∑ t : {j : Fin p // k ≤ j.val}, x t * P2M_ECIPM.A Y₀ S₀ k a t.1 := by
        intro a
        rw [← hsum (fun b => P2M_ECIPM.A Y₀ S₀ k a b)]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
      have key : star x ⬝ᵥ (Ψ Y₀ S₀ k *ᵥ x) = x' ⬝ᵥ (P2M_ECIPM.A Y₀ S₀ k *ᵥ x') := by
        rw [dotProduct]
        conv_rhs => rw [dotProduct]
        simp only [inner]
        rw [hsum (fun a => ∑ t : {j : Fin p // k ≤ j.val}, x t * P2M_ECIPM.A Y₀ S₀ k a t.1)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [star_trivial, Matrix.mulVec, dotProduct, Ψ, Matrix.submatrix_apply]
        congr 1
        exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)
      rw [key]
      exact hpos x' hx'0 hx'ne
  · have := P2M_ECIPM.d_pos_of_inv Y₀ S₀ k hk ⟨hsym, hrow, hpos⟩
    rw [d, P2M_ECIPM.colInner_eq]
    exact this
