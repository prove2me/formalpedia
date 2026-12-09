-- Prove2me | solution 1 for RobustLindbladLearn.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:06:53.00808+00:00
-- url     : https://prove2.me/submissions/d73c5b0f-424c-4daa-b603-bc1d1aa581aa

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical
open LindbladTolerant.Testing

theorem rl32_one (x y z w : Bool) :
    ∑ p : Fin 4, onePauli p x y * onePauli p z w =
      if x = w ∧ y = z then (2 : ℂ) else 0 := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [onePauli, Fin.sum_univ_four] <;> ring_nf

theorem rl32_complete {n : ℕ} (x y z w : Qubits n) :
    ∑ P : Pauli n, pauliMatrix P x y * pauliMatrix P z w =
      if x = w ∧ y = z then (2 : ℂ) ^ n else 0 := by
  simp only [pauliMatrix, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i p => onePauli p (x i) (y i) * onePauli p (z i) (w i))]
  simp only [rl32_one]
  by_cases h : x = w ∧ y = z
  · rw [if_pos h]
    rw [Finset.prod_congr rfl (fun i _ => if_pos ⟨congrFun h.1 i, congrFun h.2 i⟩)]
    simp
  · rw [if_neg h]
    have : ∃ i, ¬ (x i = w i ∧ y i = z i) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem rl32_swap4 {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → ι → ι → ι → ι → ℂ) :
    ∑ P, ∑ a, ∑ b, ∑ e, ∑ f, F P a b e f = ∑ a, ∑ b, ∑ e, ∑ f, ∑ P, F P a b e f := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]

/-- `∑_P tr(P X) tr(P Y) = 2^n tr(X Y)`. -/
theorem rl32_first {n : ℕ} (X Y : Op (Qubits n)) :
    ∑ P : Pauli n, (pauliMatrix P * X).trace * (pauliMatrix P * Y).trace =
      2 ^ n * (X * Y).trace := by
  have h : ∀ P : Pauli n, (pauliMatrix P * X).trace * (pauliMatrix P * Y).trace =
      ∑ a, ∑ b, ∑ e, ∑ f, (pauliMatrix P e f * pauliMatrix P a b) * (X f e * Y b a) := by
    intro P
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => by ring))))
  simp only [h]
  rw [rl32_swap4]
  simp only [← Finset.sum_mul, rl32_complete]
  have inner : ∀ x x₁ : Qubits n, ∑ x₂ : Qubits n, ∑ x₃ : Qubits n,
      (if x₂ = x₁ ∧ x₃ = x then (2 : ℂ) ^ n else 0) * (X x₃ x₂ * Y x₁ x) =
        2 ^ n * (X x x₁ * Y x₁ x) := by
    intro x x₁
    rw [Finset.sum_eq_single x₁ (fun b _ hb => Finset.sum_eq_zero (fun c _ => by
      rw [if_neg (fun h => hb h.1), zero_mul])) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg (fun h => hb h.2), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos ⟨rfl, rfl⟩]
  simp only [inner]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]

/-- `∑_Q tr(Q X Q Y) = 2^n tr X tr Y`. -/
theorem rl32_second {n : ℕ} (X Y : Op (Qubits n)) :
    ∑ Q : Pauli n, (pauliMatrix Q * X * pauliMatrix Q * Y).trace =
      2 ^ n * X.trace * Y.trace := by
  have h : ∀ Q : Pauli n, (pauliMatrix Q * X * pauliMatrix Q * Y).trace =
      ∑ a, ∑ d, ∑ c, ∑ b, (pauliMatrix Q a b * pauliMatrix Q c d) * (X b c * Y d a) := by
    intro Q
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun d _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun b _ => by ring))))
  simp only [h]
  rw [rl32_swap4]
  simp only [← Finset.sum_mul, rl32_complete]
  have inner : ∀ x x₁ : Qubits n, ∑ x₂ : Qubits n, ∑ x₃ : Qubits n,
      (if x = x₁ ∧ x₃ = x₂ then (2 : ℂ) ^ n else 0) * (X x₃ x₂ * Y x₁ x) =
        if x = x₁ then 2 ^ n * ∑ x₂ : Qubits n, X x₂ x₂ * Y x₁ x else 0 := by
    intro x x₁
    by_cases hx : x = x₁
    · rw [if_pos hx, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      rw [Finset.sum_eq_single x₂ (fun b _ hb => by rw [if_neg (fun h => hb h.2), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos ⟨hx, rfl⟩]
    · rw [if_neg hx]
      exact Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => by
        rw [if_neg (fun h => hx h.1), zero_mul]))
  simp only [inner, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem rl32_cyc {I : Type} [Fintype I] [DecidableEq I] (a q b c d : Matrix I I ℂ) :
    (a * q * b * (c * q * d)).trace = (q * (b * c) * q * (d * a)).trace := by
  rw [show a * q * b * (c * q * d) = a * (q * (b * c) * q * d) by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm a, Matrix.mul_assoc (q * (b * c) * q) d a]

open RobustLindbladLearn in
theorem solution (n : ℕ) (A B C D : MOp n) :
    ∑ P : Pauli n, ∑ Q : Pauli n, (pm P * A * pm Q * B).trace * (pm P * C * pm Q * D).trace =
      (4 : ℂ) ^ n * (A * D).trace * (B * C).trace := by
  simp only [pm]
  rw [Finset.sum_comm]
  have h1 : ∀ Q : Pauli n, ∑ P : Pauli n,
      (pauliMatrix P * A * pauliMatrix Q * B).trace * (pauliMatrix P * C * pauliMatrix Q * D).trace
      = 2 ^ n * (pauliMatrix Q * (B * C) * pauliMatrix Q * (D * A)).trace := by
    intro Q
    have e : ∀ P : Pauli n,
        (pauliMatrix P * A * pauliMatrix Q * B).trace * (pauliMatrix P * C * pauliMatrix Q * D).trace
        = (pauliMatrix P * (A * pauliMatrix Q * B)).trace *
          (pauliMatrix P * (C * pauliMatrix Q * D)).trace := by
      intro P
      rw [Matrix.mul_assoc (pauliMatrix P * A), Matrix.mul_assoc (pauliMatrix P),
        Matrix.mul_assoc (pauliMatrix P * C), Matrix.mul_assoc (pauliMatrix P),
        ← Matrix.mul_assoc A, ← Matrix.mul_assoc C]
    rw [Finset.sum_congr rfl (fun P _ => e P), rl32_first]
    rw [rl32_cyc]
  simp only [h1, ← Finset.mul_sum, rl32_second]
  rw [show (4 : ℂ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  rw [Matrix.trace_mul_comm D A]
  ring
