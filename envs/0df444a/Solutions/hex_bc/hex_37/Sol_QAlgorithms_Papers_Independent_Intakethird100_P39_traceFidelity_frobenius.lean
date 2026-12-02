-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P39.traceFidelity_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:44:40.019154+00:00
-- url     : https://prove2.me/submissions/2a244e87-97f2-46e9-acc6-3db01382b32b

import Definitions.hex_2f.hex_f8.Def_QAlgorithms_Papers_Independent_Intakethird100_P39
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P39

private theorem trace_star_mul_self {I : Type*} [Fintype I]
    (A : Matrix I I ℂ) :
    (Matrix.trace (star A * A)).re = ∑ a, ∑ b, Complex.normSq (A a b) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply,
    Complex.star_def, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Finset.sum_comm

private theorem trace_star_mul_swap {I : Type*} [Fintype I]
    (A B : Matrix I I ℂ) :
    (Matrix.trace (star A * B)).re = (Matrix.trace (star B * A)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply,
    Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem solution (n : ℕ)
    (U V : Matrix (Qubits n) (Qubits n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    traceFidelity U V = (Matrix.trace (star V * U)).re / (2 : ℝ) ^ n ∧
    traceFidelity U V = 1 -
      (∑ a : Qubits n, ∑ b : Qubits n, Complex.normSq ((V - U) a b)) /
        (2 * (2 : ℝ) ^ n) := by
  refine ⟨rfl, ?_⟩
  have hnorm := trace_star_mul_self (V-U)
  have hcross := trace_star_mul_swap U V
  have hdim : (Matrix.trace (1 : Matrix (Qubits n) (Qubits n) ℂ)).re = (2 : ℝ)^n := by
    rw [Matrix.trace_one, Complex.natCast_re]
    simp [Qubits]
  rw [star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Unitary.star_mul_self_of_mem hV, Unitary.star_mul_self_of_mem hU,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, hdim, hcross] at hnorm
  unfold traceFidelity
  rw [← hnorm]
  have hn : (2 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring
