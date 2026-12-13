-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_I_6
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:41:37.326664+00:00
-- url     : https://prove2.me/submissions/771e29b9-9e9e-4779-8103-eb7151a1f2ed

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal
set_option autoImplicit false
theorem bn_spec {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ i, 0 ≤ d i) ∧
      A = U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, ?_, ?_, hA.eigenvalues_nonneg, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff.1 (hA.1.eigenvectorUnitary).2
  · exact Matrix.mem_unitaryGroup_iff'.1 (hA.1.eigenvectorUnitary).2
  · have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

theorem bn_conj_mul {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (h : Uᴴ * U = 1)
    (a b : n → ℂ) : (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ) =
      U * Matrix.diagonal (fun i => a i * b i) * Uᴴ := by
  calc (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
      = U * Matrix.diagonal a * (Uᴴ * U) * Matrix.diagonal b * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem bn_pinv {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ K : Matrix n n ℂ, Kᴴ = K ∧ K * A = A * K ∧ A * K * A = A ∧ K * A * K = K := by
  obtain ⟨U, d, h1, h2, hd, h⟩ := bn_spec hA
  refine ⟨U * Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * Uᴴ, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 3
    ext i
    simp
  · rw [h, bn_conj_mul h2, bn_conj_mul h2]
    simp only [mul_comm]
  · rw [h, bn_conj_mul h2, bn_conj_mul h2]
    congr 3
    ext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_mul_cancel]
  · rw [h, bn_conj_mul h2, bn_conj_mul h2]
    congr 3
    ext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    by_cases h0 : d i = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0, one_mul]

theorem bn_proj_diag {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ} (h1 : Qᴴ = Q)
    (h2 : Q * Q = Q) : (1 - Q).PosSemidef := by
  have : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul, h2]
    simp
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

open DupuisDecoupling.Decoupling in
theorem bn_pi_right {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {V : Matrix A B ℂ} (hV : IsPartialIsometry V) : V * Vᴴ * V = V := by
  classical
  have hP : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := hV
  have h : (V * Vᴴ * V - V)ᴴ * (V * Vᴴ * V - V) = 0 := by
    have e : (V * Vᴴ * V - V)ᴴ * (V * Vᴴ * V - V) =
        (Vᴴ * V) * (Vᴴ * V) * (Vᴴ * V) - (Vᴴ * V) * (Vᴴ * V) - ((Vᴴ * V) * (Vᴴ * V) - Vᴴ * V) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e, hP, hP]; simp
  exact sub_eq_zero.1 (Matrix.conjTranspose_mul_self_eq_zero.1 h)

theorem bn_row {A B : Type} [Fintype B] (X : Matrix A B ℂ) (a : A) :
    ((X * Xᴴ) a a).re = ∑ b, ‖X a b‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

open DupuisDecoupling.Decoupling in
theorem solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℂ) :
    IsGreatest {r : ℝ | ∃ V : Matrix A B ℂ, IsPartialIsometry V ∧ r = ‖(V * M).trace‖}
      (WildeQIT.traceNorm M) := by
  have hS : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH : (CFC.sqrt (Mᴴ * M)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have hHH : CFC.sqrt (Mᴴ * M) * CFC.sqrt (Mᴴ * M) = Mᴴ * M :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hS)
  unfold WildeQIT.traceNorm
  set H := CFC.sqrt (Mᴴ * M) with hHdef
  constructor
  · obtain ⟨K, k1, k2, k3, k4⟩ := bn_pinv hH
    refine ⟨K * Mᴴ, ?_, ?_⟩
    · change (K * Mᴴ)ᴴ * (K * Mᴴ) * ((K * Mᴴ)ᴴ * (K * Mᴴ)) = (K * Mᴴ)ᴴ * (K * Mᴴ)
      have e : K * K * (Mᴴ * M) * (K * K) = K * K := by
        rw [← hHH]
        calc K * K * (H * H) * (K * K) = K * (K * H) * (H * K) * K := by
              simp only [Matrix.mul_assoc]
          _ = K * (H * K) * (K * H) * K := by rw [k2]
          _ = (K * H * K) * (K * H * K) := by simp only [Matrix.mul_assoc]
          _ = K * K := by rw [k4]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, k1]
      calc M * K * (K * Mᴴ) * (M * K * (K * Mᴴ)) = M * (K * K * (Mᴴ * M) * (K * K)) * Mᴴ := by
            simp only [Matrix.mul_assoc]
        _ = M * K * (K * Mᴴ) := by rw [e]; simp only [Matrix.mul_assoc]
    · have e : K * Mᴴ * M = H := by
        rw [Matrix.mul_assoc, ← hHH, ← Matrix.mul_assoc, k2, k3]
      rw [e]
      have h0 : 0 ≤ H.trace := hH.trace_nonneg
      have h3 := Complex.le_def.1 h0
      have h4 : H.trace = ((H.trace.re : ℝ) : ℂ) := Complex.ext rfl h3.2.symm
      conv_rhs => rw [h4]
      rw [Complex.norm_real, Real.norm_of_nonneg h3.1]
  · rintro r ⟨V, hV, rfl⟩
    obtain ⟨U, d, h1, h2, hd, h⟩ := bn_spec hH
    have htr : H.trace.re = ∑ a, d a := by
      rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.re_sum]
      simp
    have ht : (V * M).trace = ∑ a, ∑ b, (Uᴴ * V) a b * (M * U) b a := by
      have : (V * M).trace = ((Uᴴ * V) * (M * U)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
        have : V * (M * U) * Uᴴ = V * M := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
        rw [this]
      rw [this]; rfl
    rw [htr, ht]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have hc : ∑ b, ‖(M * U) b a‖ ^ 2 = d a ^ 2 := by
      have e1 := bn_row (M * U)ᴴ a
      have e2 : (M * U)ᴴ * ((M * U)ᴴ)ᴴ = Matrix.diagonal fun i => ((d i : ℂ) * (d i : ℂ)) := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Mᴴ, ← hHH, h, bn_conj_mul h2]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul,
          Matrix.mul_assoc, h2, Matrix.mul_one]
      rw [e2, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re] at e1
      rw [pow_two, e1]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_apply, norm_star]
    have hr : ∑ b, ‖(Uᴴ * V) a b‖ ^ 2 ≤ 1 := by
      rw [← bn_row]
      have hp := bn_proj_diag (Q := V * Vᴴ) (by simp) (by
        rw [← Matrix.mul_assoc, bn_pi_right hV])
      have hp2 := hp.conjTranspose_mul_mul_same U
      have e : Uᴴ * (1 - V * Vᴴ) * U = 1 - (Uᴴ * V) * (Uᴴ * V)ᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [e] at hp2
      have := (Complex.le_def.1 (hp2.diag_nonneg (i := a))).1
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
        Complex.zero_re] at this
      linarith
    calc ‖∑ b, (Uᴴ * V) a b * (M * U) b a‖ ≤ ∑ b, ‖(Uᴴ * V) a b‖ * ‖(M * U) b a‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_mul_le _ _))
      _ ≤ √(∑ b, ‖(Uᴴ * V) a b‖ ^ 2) * √(∑ b, ‖(M * U) b a‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ 1 * d a := by
          rw [hc, Real.sqrt_sq (hd a)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 hr) (hd a)
      _ = d a := one_mul _
