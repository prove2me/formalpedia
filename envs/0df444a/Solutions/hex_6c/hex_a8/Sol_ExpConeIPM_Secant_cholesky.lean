-- Prove2me | solution 1 for ExpConeIPM.Secant.cholesky
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:07.642359+00:00
-- url     : https://prove2.me/submissions/27bcbb1c-3124-4e76-b645-fc4028acc6a4

import Mathlib
import Definitions.hex_b0.hex_22.Def_ExpConeIPM_Secant_Recursion

open Matrix ExpConeIPM.Secant

variable {n p : ℕ}

private noncomputable def gram (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :=
  (Ys Y₀ S₀ k)ᵀ * Ss Y₀ S₀ k

private lemma pivot_eq (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    d Y₀ S₀ j = gram Y₀ S₀ j j j := by
  rw [d, colInner, unitVec, mulVec_single_one, mulVec_single_one]
  rfl

-- Both members of the pair undergo the same right multiplication.
private lemma gram_succ (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p)
    (hs : (gram Y₀ S₀ j)ᵀ = gram Y₀ S₀ j) :
    let q := (Real.sqrt (d Y₀ S₀ j))⁻¹ • unitVec j
    let z := gram Y₀ S₀ j *ᵥ q
    let P := 1 - vecMulVec q z
    gram Y₀ S₀ (j.val + 1) = Pᵀ * gram Y₀ S₀ j * P := by
  intro q z P
  let Y := Ys Y₀ S₀ j
  let S := Ss Y₀ S₀ j
  have hY : (Y *ᵥ q) ᵥ* S = z := by
    rw [vecMul_mulVec, ← mulVec_transpose]
    exact congrArg (fun A => A *ᵥ q) hs
  have hS : (S *ᵥ q) ᵥ* Y = z := by
    rw [vecMul_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose]
    rfl
  have hp : pair Y₀ S₀ (j.val + 1) = (Y * P, S * P) := by
    rw [pair, dif_pos j.isLt]
    change step j Y S = _
    have hq : q = (Real.sqrt (colInner Y S j))⁻¹ • unitVec j := rfl
    have hv := mulVec_smul Y (Real.sqrt (colInner Y S j))⁻¹ (unitVec j)
    have hu := mulVec_smul S (Real.sqrt (colInner Y S j))⁻¹ (unitVec j)
    rw [← hq] at hv hu
    simp only [step, ← hv, ← hu, vecMulVec_mul, hY, hS, P, Matrix.mul_sub,
      Matrix.mul_one, mul_vecMulVec]
  change (pair Y₀ S₀ (j.val + 1)).1ᵀ * (pair Y₀ S₀ (j.val + 1)).2 = Pᵀ * (Yᵀ * S) * P
  rw [hp]
  simp only [transpose_mul, Matrix.mul_assoc]

private lemma rank_one_reduction (A : Matrix (Fin p) (Fin p) ℝ) (hs : Aᵀ = A)
    (q z : Fin p → ℝ) (hz : A *ᵥ q = z) (hu : q ⬝ᵥ z = 1) :
    (1 - vecMulVec q z)ᵀ * A * (1 - vecMulVec q z) = A - vecMulVec z z := by
  have hz' : q ᵥ* A = z := by rw [← mulVec_transpose, hs, hz]
  rw [transpose_sub, transpose_one, transpose_vecMulVec, Matrix.sub_mul, Matrix.one_mul,
    vecMulVec_mul, hz', Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec,
    hz, Matrix.mul_sub, Matrix.mul_one, vecMulVec_mul_vecMulVec, dotProduct_comm z q,
    hu, one_smul, sub_self, sub_zero]

-- The quadratic form is positive whenever some unprocessed coordinate is nonzero.
private def Good (k : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Aᵀ = A ∧
  (∀ i : Fin p, i.val < k → ∀ b, A i b = 0) ∧
  (∀ i : Fin p, k ≤ i.val → ∀ x : Fin p → ℝ, x i ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x))

private lemma advance (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p)
    (h : Good j.val (gram Y₀ S₀ j)) :
    Good (j.val + 1) (gram Y₀ S₀ (j.val + 1)) ∧
    gram Y₀ S₀ (j.val + 1) = gram Y₀ S₀ j - vecMulVec ((L Y₀ S₀).col j) ((L Y₀ S₀).col j) := by
  let A := gram Y₀ S₀ j
  let t := (Real.sqrt (d Y₀ S₀ j))⁻¹
  let q := t • unitVec j
  let z := A *ᵥ q
  let P := 1 - vecMulVec q z
  obtain ⟨hs, hzero, hpos⟩ := h
  have hd : 0 < d Y₀ S₀ j := by
    rw [pivot_eq]
    have he := hpos j le_rfl (unitVec j) (by simp [unitVec])
    rw [unitVec, single_dotProduct, one_mul, mulVec_single_one] at he
    exact he
  have hz (i : Fin p) : z i = t * A i j := by
    simp only [z, q, mulVec_smul, unitVec, mulVec_single_one, Pi.smul_apply, smul_eq_mul]
    rfl
  have ht : t * z j = 1 := by
    rw [hz, ← mul_assoc, ← sq]
    change ((Real.sqrt (d Y₀ S₀ j))⁻¹)^2 * gram Y₀ S₀ j j j = 1
    rw [inv_pow, Real.sq_sqrt hd.le, ← pivot_eq, inv_mul_cancel₀ hd.ne']
  have hu : q ⬝ᵥ z = 1 := by
    simp only [q, smul_dotProduct, unitVec, single_dotProduct, one_mul, smul_eq_mul, ht]
  have hcong : gram Y₀ S₀ (j.val + 1) = Pᵀ * A * P := gram_succ Y₀ S₀ j hs
  have hsub : gram Y₀ S₀ (j.val + 1) = A - vecMulVec z z :=
    hcong.trans (rank_one_reduction A hs q z rfl hu)
  have hcol : (L Y₀ S₀).col j = z := by
    change t • (A *ᵥ unitVec j) = A *ᵥ (t • unitVec j)
    rw [mulVec_smul]
  refine ⟨⟨?_, ?_, ?_⟩, by rw [hcol]; exact hsub⟩
  · rw [hsub, transpose_sub, transpose_vecMulVec, show Aᵀ = A from hs]
  · intro i hi b
    rw [hsub, Matrix.sub_apply, vecMulVec_apply]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
    · rw [hz i, show A i j = 0 from hzero i hi' j, show A i b = 0 from hzero i hi' b]
      simp
    · have hij : i = j := Fin.ext hi'
      have hab : A b j = A j b := congrArg (fun B => B j b) hs
      rw [hij, hz b, hab, ← mul_assoc, mul_comm (z j), ht, one_mul, sub_self]
  · intro i hi x hx
    have hij : i ≠ j := by omega
    have hpx : (P *ᵥ x) i = x i := by
      rw [show P = 1 - vecMulVec q z from rfl, sub_mulVec, one_mulVec, vecMulVec_mulVec]
      simp [q, unitVec, Pi.single_eq_of_ne hij]
    rw [hcong, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    exact hpos i (by omega) (P *ᵥ x) (by rw [hpx]; exact hx)

theorem solution {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef) :
    L Y₀ S₀ * (L Y₀ S₀)ᵀ = Y₀ᵀ * S₀ := by
  have hgood (k : ℕ) (hk : k ≤ p) : Good k (gram Y₀ S₀ k) := by
    induction k with
    | zero =>
      change Good 0 (Y₀ᵀ * S₀)
      refine ⟨isHermitian_iff_isSymm.mp hPD.isHermitian, ?_, ?_⟩
      · intro i hi; omega
      · intro i _ x hx
        have hne : x ≠ 0 := fun he => hx (congrFun he i)
        simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hne
    | succ k ih =>
      exact (advance Y₀ S₀ ⟨k, hk⟩ (ih (by omega))).1
  ext a b
  let f := fun k => gram Y₀ S₀ k a b
  have hp : f p = 0 := (hgood p le_rfl).2.1 a a.isLt b
  rw [Matrix.mul_apply]
  calc
    _ = ∑ j : Fin p, (f j.val - f (j.val + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [(advance Y₀ S₀ j (hgood j j.isLt.le)).2, Matrix.sub_apply, sub_sub_cancel,
        vecMulVec_apply]
      rfl
    _ = f 0 - f p := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i + 1)), Finset.sum_range_sub']
    _ = _ := by rw [hp, sub_zero]; rfl
