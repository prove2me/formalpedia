-- Prove2me | solution 1 for RealQT.proposition_B_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:23:44.573101+00:00
-- url     : https://prove2.me/submissions/745828ad-2fdb-449d-a0c4-51fb7342158c

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace P2M_7bcd3bbe

open Matrix

/-- Splitting off the last fold. -/
def splitE (m : ℕ) : (Fin (m + 1) → Fin 2) ≃ (Fin m → Fin 2) × Fin 2 where
  toFun x := (Fin.init x, x (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by simp
  right_inv p := by simp

/-- The Kronecker-form `Ī` step. -/
noncomputable def Xm {N : Type*} (P Q : Matrix N N ℝ) : Matrix (N × Fin 2) (N × Fin 2) ℝ :=
  (1 / 2 : ℝ) • (P ⊗ₖ I2 - Q ⊗ₖ J2)

/-- The Kronecker-form `J̄` step. -/
noncomputable def Ym {N : Type*} (P Q : Matrix N N ℝ) : Matrix (N × Fin 2) (N × Fin 2) ℝ :=
  (1 / 2 : ℝ) • (Q ⊗ₖ I2 + P ⊗ₖ J2)

lemma Ibar_succ_succ (k : ℕ) :
    Ibar (k + 1 + 1) = (Xm (Ibar (k + 1)) (Jbar (k + 1))).submatrix
      (splitE (k + 1)) (splitE (k + 1)) := by
  ext x y
  rfl

lemma Jbar_succ_succ (k : ℕ) :
    Jbar (k + 1 + 1) = (Ym (Ibar (k + 1)) (Jbar (k + 1))).submatrix
      (splitE (k + 1)) (splitE (k + 1)) := by
  ext x y
  rfl

lemma Ibar_one : Ibar 1 = I2.submatrix (Equiv.funUnique (Fin 1) (Fin 2))
    (Equiv.funUnique (Fin 1) (Fin 2)) := by
  ext x y
  rfl

lemma Jbar_one : Jbar 1 = J2.submatrix (Equiv.funUnique (Fin 1) (Fin 2))
    (Equiv.funUnique (Fin 1) (Fin 2)) := by
  ext x y
  rfl

lemma J2_mul_J2 : J2 * J2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_two]

lemma trace_I2 : I2.trace = 2 := by
  simp [I2, Matrix.trace_one]

lemma trace_J2 : J2.trace = 0 := by
  simp [J2, Matrix.trace_fin_two]

lemma trace_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix n n ℝ) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

lemma submatrix_neg' {m n : Type*} (A : Matrix n n ℝ) (e : m → n) :
    (-A).submatrix e e = -(A.submatrix e e) := rfl

lemma neg_kron {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

lemma kron_neg {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

lemma abstract_step {T : Type*} [Ring T] [Algebra ℝ T] (p q j : T)
    (hpp : p * p = p) (hqq : q * q = -p) (hpq : p * q = q) (hqp : q * p = q)
    (hjj : j * j = -1) (hpj : j * p = p * j) (hqj : j * q = q * j) :
    (1 / 2 : ℝ) • (p - q * j) = ((1 / 2 : ℝ) • (p - q * j)) * ((1 / 2 : ℝ) • (p - q * j)) ∧
    (1 / 2 : ℝ) • (p - q * j) = -(((1 / 2 : ℝ) • (q + p * j)) * ((1 / 2 : ℝ) • (q + p * j))) ∧
    (1 / 2 : ℝ) • (q + p * j) = ((1 / 2 : ℝ) • (q + p * j)) * ((1 / 2 : ℝ) • (p - q * j)) ∧
    (1 / 2 : ℝ) • (q + p * j) = ((1 / 2 : ℝ) • (p - q * j)) * ((1 / 2 : ℝ) • (q + p * j)) := by
  have hpp' : ∀ x, p * (p * x) = p * x := fun x => by rw [← mul_assoc, hpp]
  have hqq' : ∀ x, q * (q * x) = -(p * x) := fun x => by rw [← mul_assoc, hqq, neg_mul]
  have hpq' : ∀ x, p * (q * x) = q * x := fun x => by rw [← mul_assoc, hpq]
  have hqp' : ∀ x, q * (p * x) = q * x := fun x => by rw [← mul_assoc, hqp]
  have hjj' : ∀ x, j * (j * x) = -x := fun x => by rw [← mul_assoc, hjj, neg_mul, one_mul]
  have hpj' : ∀ x, j * (p * x) = p * (j * x) := fun x => by rw [← mul_assoc, hpj, mul_assoc]
  have hqj' : ∀ x, j * (q * x) = q * (j * x) := fun x => by rw [← mul_assoc, hqj, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [smul_mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hpp, hqq, hpq,
    hqp, hjj, hpj, hqj, hpp', hqq', hpq', hqp', hpj', hqj', mul_neg, neg_neg,
    mul_one] <;>
  module

lemma kron_rel {N : Type*} [Fintype N] [DecidableEq N] (P Q : Matrix N N ℝ)
    (hPP : P = P * P) (hPQQ : P = -(Q * Q)) (hQQP : Q = Q * P) (hQPQ : Q = P * Q) :
    Xm P Q = Xm P Q * Xm P Q ∧ Xm P Q = -(Ym P Q * Ym P Q) ∧
      Ym P Q = Ym P Q * Xm P Q ∧ Ym P Q = Xm P Q * Ym P Q := by
  have hQQ : Q * Q = -P := by rw [hPQQ, neg_neg]
  have hpp : (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← mul_kronecker_mul, ← hPP, mul_one]
  have hqq : (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      -(P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [← mul_kronecker_mul, hQQ, mul_one, neg_kron]
  have hpq : (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← mul_kronecker_mul, ← hQPQ, mul_one]
  have hqp : (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← mul_kronecker_mul, ← hQQP, mul_one]
  have hjj : ((1 : Matrix N N ℝ) ⊗ₖ J2) * ((1 : Matrix N N ℝ) ⊗ₖ J2) = -1 := by
    rw [← mul_kronecker_mul, mul_one, J2_mul_J2, kron_neg, one_kronecker_one]
  have hpj : ((1 : Matrix N N ℝ) ⊗ₖ J2) * (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 : Matrix N N ℝ) ⊗ₖ J2) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul]
  have hqj : ((1 : Matrix N N ℝ) ⊗ₖ J2) * (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 : Matrix N N ℝ) ⊗ₖ J2) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul]
  have key := abstract_step _ _ _ hpp hqq hpq hqp hjj hpj hqj
  have e1 : Q ⊗ₖ J2 = (Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 : Matrix N N ℝ) ⊗ₖ J2) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have e2 : P ⊗ₖ J2 = (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 : Matrix N N ℝ) ⊗ₖ J2) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have e3 : P ⊗ₖ I2 = P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  have e4 : Q ⊗ₖ I2 = Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  simp only [Xm, Ym]
  rw [e1, e2, e3, e4]
  exact key

lemma trace_Xm {N : Type*} [Fintype N] (P Q : Matrix N N ℝ) : (Xm P Q).trace = P.trace := by
  simp only [Xm, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_kronecker, trace_I2, trace_J2,
    smul_eq_mul]
  ring

lemma main_props (k : ℕ) :
    Ibar (k + 1) = Ibar (k + 1) * Ibar (k + 1) ∧ Ibar (k + 1) = -(Jbar (k + 1) * Jbar (k + 1)) ∧
    Jbar (k + 1) = Jbar (k + 1) * Ibar (k + 1) ∧ Jbar (k + 1) = Ibar (k + 1) * Jbar (k + 1) ∧
    (Ibar (k + 1)).trace = 2 := by
  induction k with
  | zero =>
    show Ibar 1 = Ibar 1 * Ibar 1 ∧ Ibar 1 = -(Jbar 1 * Jbar 1) ∧
      Jbar 1 = Jbar 1 * Ibar 1 ∧ Jbar 1 = Ibar 1 * Jbar 1 ∧ (Ibar 1).trace = 2
    rw [Ibar_one, Jbar_one]
    simp only [Matrix.submatrix_mul_equiv, trace_submatrix_equiv, trace_I2]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [I2, mul_one]
    · rw [← submatrix_neg', J2_mul_J2, neg_neg]; rfl
    · rw [I2, mul_one]
    · rw [I2, one_mul]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨k1, k2, k3, k4⟩ := kron_rel (Ibar (k + 1)) (Jbar (k + 1)) h1 h2 h3 h4
    rw [Ibar_succ_succ, Jbar_succ_succ]
    simp only [Matrix.submatrix_mul_equiv, trace_submatrix_equiv, trace_Xm]
    exact ⟨by rw [← k1], by rw [← submatrix_neg', ← k2], by rw [← k3], by rw [← k4], h5⟩

end P2M_7bcd3bbe

open P2M_7bcd3bbe in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (Ibar n = Ibar n * Ibar n ∧ Ibar n = -(Jbar n * Jbar n) ∧
      Jbar n = Jbar n * Ibar n ∧ Jbar n = Ibar n * Jbar n) ∧
    (∀ z w : ℂ, (z * w).re • Ibar n + (z * w).im • Jbar n =
        (z.re • Ibar n + z.im • Jbar n) * (w.re • Ibar n + w.im • Jbar n)) ∧
    Module.finrank ℝ (LinearMap.range (Matrix.toLin' (Ibar n))) = 2 ∧
    ∀ W : Submodule ℝ ((Fin n → Fin 2) → ℝ),
      W ≤ LinearMap.range (Matrix.toLin' (Ibar n)) →
      (∀ v ∈ W, Matrix.toLin' (Jbar n) v ∈ W) →
      W = ⊥ ∨ W = LinearMap.range (Matrix.toLin' (Ibar n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := main_props k
  set P := Ibar (k + 1) with hPdef
  set Q := Jbar (k + 1) with hQdef
  have hQQ : Q * Q = -P := by rw [h2, neg_neg]
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) = 2 := by
    have hidem : IsIdempotentElem (Matrix.toLin' P) := by
      unfold IsIdempotentElem
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← h1]
    have htr := (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace
    rw [Matrix.trace_toLin'_eq, h5] at htr
    exact_mod_cast htr.symm
  refine ⟨⟨h1, h2, h3, h4⟩, ?_, hrank, ?_⟩
  · intro z w
    simp only [Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_smul_comm, ← h1, ← h3,
      ← h4, hQQ]
    module
  · intro W hW hJ
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hvV := hW hvW
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 hvV
    have hPv : P *ᵥ v = v := by
      rw [← hu, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← h1]
    have hQQv : Q *ᵥ (Q *ᵥ v) = -v := by
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.neg_mulVec, hPv]
    have hQvW : Q *ᵥ v ∈ W := by
      have := hJ v hvW
      rwa [Matrix.toLin'_apply] at this
    have hli : LinearIndependent ℝ ![v, Q *ᵥ v] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h2' : s • (Q *ᵥ v) - t • v = 0 := by
        have := congrArg (fun x => Q *ᵥ x) hst
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hQQv, Matrix.mulVec_zero] at this
        rw [← this]
        module
      have h3' : (s ^ 2 + t ^ 2) • v = 0 := by
        calc (s ^ 2 + t ^ 2) • v
            = s • (s • v + t • (Q *ᵥ v)) - t • (s • (Q *ᵥ v) - t • v) := by module
          _ = 0 := by rw [hst, h2']; simp
      have h4' : s ^ 2 + t ^ 2 = 0 := by
        rcases smul_eq_zero.1 h3' with h | h
        · exact h
        · exact absurd h hv0
      constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
    have hspan : Submodule.span ℝ (Set.range ![v, Q *ᵥ v]) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hvW
      · exact hQvW
    have h2le : 2 ≤ Module.finrank ℝ W := by
      have := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli] at this
      simpa using this
    exact Submodule.eq_of_le_of_finrank_le hW (by rw [hrank]; exact h2le)
