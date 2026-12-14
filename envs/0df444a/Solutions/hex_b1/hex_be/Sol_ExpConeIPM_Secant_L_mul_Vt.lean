-- Prove2me | solution 1 for ExpConeIPM.Secant.L_mul_Vt
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:08.69829+00:00
-- url     : https://prove2.me/submissions/4d92f15a-a54d-4412-ac98-f66b56e144de

import Mathlib
import Definitions.hex_b0.hex_22.Def_ExpConeIPM_Secant_Recursion

open Matrix ExpConeIPM.Secant

variable {n p : ℕ}

private theorem paired_symm (Y S : Matrix (Fin n) (Fin p) ℝ) (hPD : (Yᵀ * S).PosDef)
    (x y : Fin p → ℝ) :
    (S *ᵥ x) ⬝ᵥ (Y *ᵥ y) = (Y *ᵥ x) ⬝ᵥ (S *ᵥ y) := by
  have ht : (Yᵀ * S)ᵀ = Yᵀ * S := isHermitian_iff_isSymm.mp hPD.isHermitian
  rw [transpose_mul, transpose_transpose] at ht
  rw [dotProduct_mulVec, vecMul_mulVec, ht, ← vecMul_mulVec, ← dotProduct_mulVec]

private theorem col_update (Y S : Matrix (Fin n) (Fin p) ℝ) (j i : Fin p) (t : ℝ) :
    (Y - vecMulVec (t • Y.col j) (t • Y.col j) * S).col i =
    Y.col i - (t ^ 2 * (Y.col j ⬝ᵥ S.col i)) • Y.col j := by
  rw [vecMulVec_mul]
  funext a
  change Y a i - (t * Y a j) * ((t • Y.col j) ⬝ᵥ S.col i) =
    Y a i - (t ^ 2 * (Y.col j ⬝ᵥ S.col i)) * Y a j
  rw [smul_dotProduct, smul_eq_mul]
  ring

private theorem pivot_eq (Y S : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    d Y S j = (Ys Y S j).col j ⬝ᵥ (Ss Y S j).col j := by
  simp only [d, colInner, unitVec, mulVec_single_one]

private theorem next_cols (Y S : Matrix (Fin n) (Fin p) ℝ) (j i : Fin p) :
    (Ys Y S (j.val + 1)).col i = (Ys Y S j).col i -
      ((Real.sqrt (d Y S j))⁻¹ ^ 2 * ((Ys Y S j).col j ⬝ᵥ (Ss Y S j).col i)) •
        (Ys Y S j).col j ∧
    (Ss Y S (j.val + 1)).col i = (Ss Y S j).col i -
      ((Real.sqrt (d Y S j))⁻¹ ^ 2 * ((Ss Y S j).col j ⬝ᵥ (Ys Y S j).col i)) •
        (Ss Y S j).col j := by
  have hp : pair Y S (j.val + 1) = step j (Ys Y S j) (Ss Y S j) := by
    rw [pair, dif_pos j.isLt]
    rfl
  change (pair Y S (j.val + 1)).1.col i = _ ∧ (pair Y S (j.val + 1)).2.col i = _
  rw [hp]
  simp only [step, d, unitVec, mulVec_single_one, col_update, and_self]

-- Both matrices use the same column coefficients. The untouched rows of the
-- coefficient matrix are identity rows, and the finished columns are zero.
private theorem common_coeffs (Y S : Matrix (Fin n) (Fin p) ℝ) (hPD : (Yᵀ * S).PosDef)
    (k : ℕ) (hk : k ≤ p) :
    ∃ r : Fin p → Fin p → ℝ,
      (∀ i, (Ys Y S k).col i = Y *ᵥ r i) ∧
      (∀ i, (Ss Y S k).col i = S *ᵥ r i) ∧
      (∀ i a : Fin p, k ≤ a.val → r i a = unitVec i a) ∧
      (∀ i : Fin p, i.val < k → r i = 0) := by
  induction k with
  | zero =>
    refine ⟨unitVec, ?_, ?_, fun _ _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · intro i
      exact (mulVec_single_one Y i).symm
    · intro i
      exact (mulVec_single_one S i).symm
  | succ k ih =>
    obtain ⟨r, hY, hS, ht, hz⟩ := ih (Nat.le_of_succ_le hk)
    let j : Fin p := ⟨k, hk⟩
    let c (i : Fin p) := (Real.sqrt (d Y S j))⁻¹ ^ 2 *
      ((Ys Y S k).col j ⬝ᵥ (Ss Y S k).col i)
    refine ⟨fun i => r i - c i • r j, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [(next_cols Y S j i).1, mulVec_sub, mulVec_smul, ← hY, ← hY]
    · intro i
      have hs : (Ss Y S j).col j ⬝ᵥ (Ys Y S j).col i =
          (Ys Y S j).col j ⬝ᵥ (Ss Y S j).col i := by
        simp only [show j.val = k from rfl, hY, hS]
        exact paired_symm Y S hPD _ _
      rw [(next_cols Y S j i).2, hs, mulVec_sub, mulVec_smul, ← hS, ← hS]
    · intro i a ha
      have hne : a ≠ j := by
        intro he
        subst a
        exact Nat.not_succ_le_self k ha
      have hka := Nat.le_of_succ_le ha
      simp [ht i a hka, ht j a hka, unitVec, hne]
    · intro i hi
      change r i - c i • r j = 0
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · have hc : c i = 0 := by simp [c, hS, hz i h]
        rw [hc, zero_smul, sub_zero, hz i h]
      · have he : i = j := Fin.ext h
        subst i
        have hn : r j ≠ 0 := by
          intro h0
          have hh := ht j j le_rfl
          simp [h0, unitVec] at hh
        have hd : 0 < d Y S j := by
          rw [pivot_eq, show j.val = k from rfl, hY, hS, dotProduct_mulVec,
            vecMul_mulVec, ← dotProduct_mulVec]
          simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hn
        have hc : c j = 1 := by
          change (Real.sqrt (d Y S j))⁻¹ ^ 2 * ((Ys Y S j).col j ⬝ᵥ (Ss Y S j).col j) = 1
          rw [← pivot_eq, inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
        rw [hc, one_smul, sub_self]

private theorem term_eq_diff (Y S : Matrix (Fin n) (Fin p) ℝ) (hPD : (Yᵀ * S).PosDef)
    (i j : Fin p) (a : Fin n) :
    L Y S i j * V Y S a j = Ys Y S j a i - Ys Y S (j.val + 1) a i := by
  obtain ⟨r, hY, hS, _, _⟩ := common_coeffs Y S hPD j.val j.isLt.le
  have hs : (Ys Y S j).col i ⬝ᵥ (Ss Y S j).col j =
      (Ys Y S j).col j ⬝ᵥ (Ss Y S j).col i := by
    rw [dotProduct_comm, hS, hY, hY, hS]
    exact paired_symm Y S hPD _ _
  have hL : L Y S i j =
      (Real.sqrt (d Y S j))⁻¹ * ((Ys Y S j).col j ⬝ᵥ (Ss Y S j).col i) := by
    rw [← hs]
    simp only [L, of_apply, Pi.smul_apply, smul_eq_mul, unitVec, mulVec_single_one]
    rfl
  have hV : V Y S a j = (Real.sqrt (d Y S j))⁻¹ * Ys Y S j a j := by
    simp only [V, of_apply, Pi.smul_apply, smul_eq_mul, unitVec, mulVec_single_one]
    rfl
  have hu := congrFun (next_cols Y S j i).1 a
  simp only [col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu
  rw [hL, hV, hu]
  ring

theorem solution {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef) :
    L Y₀ S₀ * (V Y₀ S₀)ᵀ = Y₀ᵀ := by
  obtain ⟨r, hY, _, _, hz⟩ := common_coeffs Y₀ S₀ hPD p le_rfl
  ext i a
  have hlast : Ys Y₀ S₀ p a i = 0 := by
    change (Ys Y₀ S₀ p).col i a = 0
    rw [hY, hz i i.isLt, mulVec_zero]
    rfl
  rw [mul_apply]
  simp only [transpose_apply, term_eq_diff Y₀ S₀ hPD]
  rw [Fin.sum_univ_eq_sum_range (fun k => Ys Y₀ S₀ k a i - Ys Y₀ S₀ (k + 1) a i),
    Finset.sum_range_sub' (fun k => Ys Y₀ S₀ k a i), hlast, sub_zero]
  rfl
