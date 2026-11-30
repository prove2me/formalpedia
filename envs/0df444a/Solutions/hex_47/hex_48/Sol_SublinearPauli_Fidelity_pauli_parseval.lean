-- Prove2me | solution 1 for SublinearPauli.Fidelity.pauli_parseval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:28.573272+00:00
-- url     : https://prove2.me/submissions/771bfc8a-14c8-47e1-8e91-8fb519781ea2

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

namespace PAAux
open DirectFidelity.State

lemma single_complete (a b c d : Fin 2) :
    ∑ P : Fin 4, pauli1 P a b * pauli1 P c d = if a = d ∧ b = c then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_four, pauli1] <;> ring_nf

lemma W_complete {n : ℕ} (a b c d : DirectFidelity.State.Q n) :
    ∑ k : DirectFidelity.State.P n, W k a b * W k c d = if a = d ∧ b = c then (2 : ℂ) ^ n else 0 := by
  simp only [W]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (P : Fin 4) => pauli1 P (a i) (b i) * pauli1 P (c i) (d i))]
  simp_rw [single_complete]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  apply propext
  simp only [funext_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · intro h i; exact ⟨h.1 i, h.2 i⟩

lemma sum_trace_mul {n : ℕ} (A B : Matrix (DirectFidelity.State.Q n) (DirectFidelity.State.Q n) ℂ) :
    ∑ k : DirectFidelity.State.P n, (A * W k).trace * (B * W k).trace = 2 ^ n * (A * B).trace := by
  have h1 : ∀ k : DirectFidelity.State.P n, (A * W k).trace * (B * W k).trace =
      ∑ x, ∑ y, ∑ u, ∑ v, A x y * B u v * (W k y x * W k v u) := by
    intro k
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : DirectFidelity.State.Q n, ∑ k : DirectFidelity.State.P n,
      ∑ y, ∑ u, ∑ v, A x y * B u v * (W k y x * W k v u) =
      ∑ y, ∑ u, ∑ v, A x y * B u v * (if y = u ∧ x = v then (2 : ℂ) ^ n else 0) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, W_complete]
  simp_rw [h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [mul_ite, ite_and]
  ring

lemma W_hermitian {n : ℕ} (k : DirectFidelity.State.P n) : Matrix.conjTranspose (W k) = W k := by
  ext x y
  simp only [Matrix.conjTranspose_apply, W]
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize k i = P
  generalize x i = a
  generalize y i = b
  fin_cases P <;> fin_cases a <;> fin_cases b <;> simp [pauli1]

lemma trace_im_zero {n : ℕ} (A : Matrix (DirectFidelity.State.Q n) (DirectFidelity.State.Q n) ℂ)
    (hA : A.IsHermitian) (k : DirectFidelity.State.P n) : ((A * W k).trace).im = 0 := by
  have h : star ((A * W k).trace) = (A * W k).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, W_hermitian, hA.eq,
      Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  simp at this
  linarith

/-- Letter ≃ Fin 4 via `Letter.index`. -/
def letterEquiv : SublinearPauli.Fidelity.Letter ≃ Fin 4 where
  toFun := SublinearPauli.Fidelity.Letter.index
  invFun := fun i => if i = 0 then SublinearPauli.Fidelity.Letter.I else if i = 1 then SublinearPauli.Fidelity.Letter.X
    else if i = 2 then SublinearPauli.Fidelity.Letter.Y else SublinearPauli.Fidelity.Letter.Z
  left_inv := by intro L; cases L <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma sum_pauliString {N : ℕ} (f : DirectFidelity.State.P N → ℝ) :
    ∑ Q : SublinearPauli.Fidelity.PauliString N, f (fun j => (Q j).index) = ∑ k : DirectFidelity.State.P N, f k := by
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => letterEquiv) _ _ (fun Q => rfl)

end PAAux

open ClassicalShadow.Linear SublinearPauli.Fidelity

open PAAux in
theorem solution {N : ℕ} (A B : Op N) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ Q : PauliString N, coeff A Q * coeff B Q = (A * B).trace.re := by
  unfold coeff DirectFidelity.State.chi
  refine Eq.trans (sum_pauliString (fun k => (A * DirectFidelity.State.W k).trace.re /
      Real.sqrt (DirectFidelity.State.dim N) * ((B * DirectFidelity.State.W k).trace.re /
      Real.sqrt (DirectFidelity.State.dim N)))) ?_
  have hd : Real.sqrt (DirectFidelity.State.dim N) * Real.sqrt (DirectFidelity.State.dim N)
      = 2 ^ N := by
    rw [Real.mul_self_sqrt (by unfold DirectFidelity.State.dim; positivity)]; rfl
  have hre : ∀ k : DirectFidelity.State.P N,
      (A * DirectFidelity.State.W k).trace.re / Real.sqrt (DirectFidelity.State.dim N) *
        ((B * DirectFidelity.State.W k).trace.re / Real.sqrt (DirectFidelity.State.dim N)) =
      ((A * DirectFidelity.State.W k).trace * (B * DirectFidelity.State.W k).trace).re / 2 ^ N := by
    intro k
    rw [Complex.mul_re, trace_im_zero A hA k, trace_im_zero B hB k, ← hd]
    field_simp
    ring
  simp_rw [hre]
  rw [← Finset.sum_div, ← Complex.re_sum, sum_trace_mul]
  have : ((2 : ℂ) ^ N * (A * B).trace).re = 2 ^ N * (A * B).trace.re := by
    rw [show (2 : ℂ) ^ N = ((2 : ℝ) ^ N : ℝ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [this]
  field_simp
