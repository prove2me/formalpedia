-- Prove2me | solution 1 for SublinearPauli.Fidelity.pauli_coefficient_constraints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:39.95684+00:00
-- url     : https://prove2.me/submissions/a2708051-5d54-4b8a-8a1a-80dc52ba5604

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol
import Theorems.hex_47.hex_48.Thm_SublinearPauli_Fidelity_pauli_parseval

open scoped ComplexOrder

namespace PAObs
open DirectFidelity.State

lemma psd_entry {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.PosSemidef)
    (a b : ι) : Complex.normSq (M a b) ≤ (M a a).re * (M b b).re := by
  have h := (hM.submatrix ![a, b]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hba : M b a = star (M a b) := by
    have := congrFun (congrFun hM.1 b) a
    simpa [Matrix.conjTranspose_apply] using this.symm
  have haa : (M a a).im = 0 := by
    have := congrFun (congrFun hM.1 a) a
    simp only [Matrix.conjTranspose_apply] at this
    have := congrArg Complex.im this
    simp at this; linarith
  have hbb : (M b b).im = 0 := by
    have := congrFun (congrFun hM.1 b) b
    simp only [Matrix.conjTranspose_apply] at this
    have := congrArg Complex.im this
    simp at this; linarith
  rw [hba, Complex.le_def] at h
  have h1 := h.1
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, haa, hbb, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at h1
  rw [Complex.normSq_apply]
  nlinarith

/-- bit flip of a Pauli index -/
def xb (P : Fin 4) : Fin 2 := if P = 1 ∨ P = 2 then 1 else 0

lemma pauli1_zero (P : Fin 4) (a b : Fin 2) (h : b ≠ a + xb P) : pauli1 P b a = 0 := by
  fin_cases P <;> fin_cases a <;> fin_cases b <;> simp_all [pauli1, xb]

lemma pauli1_norm (P : Fin 4) (a b : Fin 2) : ‖pauli1 P b a‖ ≤ 1 := by
  fin_cases P <;> fin_cases a <;> fin_cases b <;> simp [pauli1]

def flip {n : ℕ} (k : P n) (a : Q n) : Q n := fun i => a i + xb (k i)

lemma flip_flip {n : ℕ} (k : P n) (a : Q n) : flip k (flip k a) = a := by
  funext i; simp only [flip]
  generalize a i = u; generalize xb (k i) = v
  fin_cases u <;> fin_cases v <;> decide

def flipEquiv {n : ℕ} (k : P n) : Q n ≃ Q n where
  toFun := flip k
  invFun := flip k
  left_inv := flip_flip k
  right_inv := flip_flip k

lemma W_zero {n : ℕ} (k : P n) (a b : Q n) (h : b ≠ flip k a) : W k b a = 0 := by
  simp only [W]
  have : ∃ i, b i ≠ a i + xb (k i) := by
    by_contra hc; push Not at hc; exact h (funext hc)
  obtain ⟨i, hi⟩ := this
  exact Finset.prod_eq_zero (Finset.mem_univ i) (pauli1_zero _ _ _ hi)

lemma W_norm {n : ℕ} (k : P n) (a b : Q n) : ‖W k b a‖ ≤ 1 := by
  simp only [W]
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => pauli1_norm _ _ _)

lemma trace_bound {n : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (k : P n) :
    ‖(ρ * W k).trace‖ ≤ 1 := by
  have htr : ∑ a, (ρ a a).re = 1 := by
    have := congrArg Complex.re hρ.2
    simpa [Matrix.trace, Complex.re_sum] using this
  have h1 : (ρ * W k).trace = ∑ a, ρ a (flip k a) * W k (flip k a) a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (flip k a)]
    · intro b _ hb; rw [W_zero k a b hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hent : ∀ a b, ‖ρ a b‖ ≤ ((ρ a a).re + (ρ b b).re) / 2 := by
    intro a b
    have h := psd_entry ρ hρ.1 a b
    have ha := hρ.1.diag_nonneg (i := a)
    have hb := hρ.1.diag_nonneg (i := b)
    rw [Complex.le_def] at ha hb
    simp at ha hb
    have hn : ‖ρ a b‖ ^ 2 = Complex.normSq (ρ a b) := by
      rw [Complex.sq_norm]
    nlinarith [norm_nonneg (ρ a b), sq_nonneg ((ρ a a).re - (ρ b b).re)]
  calc ‖∑ a, ρ a (flip k a) * W k (flip k a) a‖
      ≤ ∑ a, ‖ρ a (flip k a) * W k (flip k a) a‖ := norm_sum_le _ _
    _ ≤ ∑ a, ((ρ a a).re + (ρ (flip k a) (flip k a)).re) / 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul]
        calc ‖ρ a (flip k a)‖ * ‖W k (flip k a) a‖ ≤ ‖ρ a (flip k a)‖ * 1 :=
              mul_le_mul_of_nonneg_left (W_norm _ _ _) (norm_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact hent _ _
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, htr]
        rw [show ∑ a, (ρ (flip k a) (flip k a)).re = ∑ a, (ρ a a).re from
          Fintype.sum_equiv (flipEquiv k) _ _ (fun a => rfl), htr]
        norm_num

end PAObs

open ClassicalShadow.Linear SublinearPauli.Fidelity

theorem solution {N : ℕ} (ρ : Op N) (hρ : WildeQIT.IsDensityOperator ρ) :
    (∀ Q : PauliString N, |coeff ρ Q| ≤ 1 / Real.sqrt ((2 : ℝ) ^ N)) ∧
      Real.sqrt (∑ Q : PauliString N, coeff ρ Q ^ 2) ≤ 1 := by
  have hH : ρ.IsHermitian := hρ.1.1
  constructor
  · intro Q
    unfold coeff DirectFidelity.State.chi DirectFidelity.State.dim
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (Complex.abs_re_le_norm _).trans (PAObs.trace_bound ρ hρ _)
  · rw [Real.sqrt_le_one]
    have hp := pauli_parseval ρ ρ hH hH
    have : ∑ Q : PauliString N, coeff ρ Q ^ 2 = ∑ Q : PauliString N, coeff ρ Q * coeff ρ Q := by
      simp [sq]
    rw [this, hp]
    have htr : ∑ a, (ρ a a).re = 1 := by
      have := congrArg Complex.re hρ.2
      simpa [Matrix.trace, Complex.re_sum] using this
    have h1 : (ρ * ρ).trace.re = ∑ a, ∑ b, Complex.normSq (ρ a b) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : ρ b a = (starRingEnd ℂ) (ρ a b) := by
        have := congrFun (congrFun hH b) a
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hba, Complex.mul_conj]; simp
    rw [h1]
    calc ∑ a, ∑ b, Complex.normSq (ρ a b) ≤ ∑ a, ∑ b, (ρ a a).re * (ρ b b).re :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => PAObs.psd_entry ρ hρ.1 a b
      _ = 1 := by rw [← Finset.sum_mul_sum, htr, one_mul]
