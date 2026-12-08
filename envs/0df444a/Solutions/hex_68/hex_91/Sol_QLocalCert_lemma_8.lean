-- Prove2me | solution 1 for QLocalCert.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:34:52.251995+00:00
-- url     : https://prove2.me/submissions/a8d33ae2-a9d3-4dbf-ad3e-1ee9d5835fb8

import Mathlib
import Definitions.hex_ea.hex_f9.Def_QLocalCert_swapOp
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_25.hex_d4.Def_WildeQIT_traceDist
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

open Matrix QLocalCert
open scoped ComplexOrder

set_option autoImplicit false

namespace QLocalCertLemma8

open scoped Kronecker

variable {d : Type} [Fintype d] [DecidableEq d]

lemma swap_mul (M : Matrix (d × d) (d × d) ℂ) (x y : d × d) :
    (swapOp d * M) x y = M x.swap y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.swap]
  · simp [swapOp]
  · intro w _ hw
    have : ¬ (x.1 = w.2 ∧ x.2 = w.1) := by
      rintro ⟨h1, h2⟩
      exact hw (Prod.ext h2.symm h1.symm)
    simp [swapOp, this]
  · simp

lemma mul_swap (M : Matrix (d × d) (d × d) ℂ) (x y : d × d) :
    (M * swapOp d) x y = M x y.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y.swap]
  · simp [swapOp]
  · intro w _ hw
    have : ¬ (w.1 = y.2 ∧ w.2 = y.1) := by
      rintro ⟨h1, h2⟩
      exact hw (Prod.ext h1 h2)
    simp [swapOp, this]
  · simp

lemma swap_sq : swapOp d * swapOp d = 1 := by
  ext x y
  rw [swap_mul]
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only [swapOp, Prod.swap_prod_mk, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a = a' ∧ b = b'
  · simp [h]
  · have : ¬ (b = b' ∧ a = a') := fun h' => h ⟨h'.2, h'.1⟩
    simp [h, this]

lemma swap_herm : (swapOp d)ᴴ = swapOp d := by
  ext x y
  simp only [Matrix.conjTranspose_apply, swapOp]
  by_cases h : x.1 = y.2 ∧ x.2 = y.1
  · have : y.1 = x.2 ∧ y.2 = x.1 := ⟨h.2.symm, h.1.symm⟩
    rw [if_pos h, if_pos this]; simp
  · have : ¬ (y.1 = x.2 ∧ y.2 = x.1) := fun h' => h ⟨h'.2.symm, h'.1.symm⟩
    rw [if_neg h, if_neg this]; simp

lemma sym_herm : (symProj d)ᴴ = symProj d := by
  simp [symProj, Matrix.conjTranspose_smul, swap_herm]

lemma anti_herm : (antisymProj d)ᴴ = antisymProj d := by
  simp [antisymProj, Matrix.conjTranspose_smul, swap_herm]

lemma sym_idem : symProj d * symProj d = symProj d := by
  have h := swap_sq (d := d)
  simp only [symProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h,
    smul_smul]
  module

lemma anti_idem : antisymProj d * antisymProj d = antisymProj d := by
  have h := swap_sq (d := d)
  simp only [antisymProj, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, h,
    smul_smul]
  module

lemma sym_add_anti : symProj d + antisymProj d = 1 := by
  simp only [symProj, antisymProj]
  module

lemma diff_eq (ρ : Matrix (d × d) (d × d) ℂ) :
    ρ - swapOp d * ρ * swapOp d =
      (2 : ℂ) • (symProj d * ρ * antisymProj d + antisymProj d * ρ * symProj d) := by
  simp only [symProj, antisymProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul,
    mul_sub, one_mul, mul_one, smul_smul, smul_add, smul_sub]
  module

lemma ptrA_eq (ρ : Matrix (d × d) (d × d) ℂ) :
    ptrA ρ = ptrB (swapOp d * ρ * swapOp d) := by
  ext i j
  simp [ptrA, ptrB, mul_swap, swap_mul]

lemma trace_ptrB_mul (M : Matrix (d × d) (d × d) ℂ) (U : Matrix d d ℂ) :
    (ptrB M * U).trace = (M * (U ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ptrB, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma kron_unitary (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    (U ⊗ₖ (1 : Matrix d d ℂ)) ∈ Matrix.unitaryGroup (d × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]

/-- Hilbert–Schmidt Cauchy–Schwarz. -/
lemma trace_gram_re {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

lemma hs_cs {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  have h1 : ‖(Aᴴ * B).trace‖ ≤ ∑ x : n × n, ‖A x.2 x.1‖ * ‖B x.2 x.1‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Finset.sum_product' (f := fun i j => star (A j i) * B j i)]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
    (fun x => ‖A x.2 x.1‖) (fun x => ‖B x.2 x.1‖)
  rw [trace_gram_re, trace_gram_re]
  rw [← Finset.sum_product' (f := fun i j => ‖A j i‖ ^ 2),
    ← Finset.sum_product' (f := fun i j => ‖B j i‖ ^ 2)]
  calc ‖(Aᴴ * B).trace‖ ^ 2 ≤ (∑ x : n × n, ‖A x.2 x.1‖ * ‖B x.2 x.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma trace_gram_nonneg {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  rw [trace_gram_re]
  positivity

lemma gram_proj {n : Type} [Fintype n] (P R : Matrix n n ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    ((P * Rᴴ)ᴴ * (P * Rᴴ)).trace = (P * (Rᴴ * R)).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP]
  have : R * P * (P * Rᴴ) = R * (P * Rᴴ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc]

lemma tr_star {n : Type} [Fintype n] (Z K : Matrix n n ℂ) :
    (Zᴴ * K).trace = star ((Z * Kᴴ).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

open scoped MatrixOrder in
lemma psd_factor {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ R : Matrix n n ℂ, M = Rᴴ * R := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  exact ⟨B, rfl⟩

theorem main (ρ : Matrix (d × d) (d × d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceDist (ptrB ρ) (ptrA ρ) / 2 ≤
        2 * WildeQIT.traceNorm (symProj d * ρ * antisymProj d) ∧
      WildeQIT.traceNorm (symProj d * ρ * antisymProj d) ≤
        Real.sqrt ((trace (antisymProj d * ρ)).re * (1 - (trace (antisymProj d * ρ)).re)) ∧
      Real.sqrt ((trace (antisymProj d * ρ)).re * (1 - (trace (antisymProj d * ρ)).re)) ≤
        Real.sqrt ((trace (antisymProj d * ρ)).re) := by
  obtain ⟨hpsd, htr⟩ := hρ
  have hρH : ρᴴ = ρ := hpsd.isHermitian
  obtain ⟨R, hR⟩ := psd_factor hpsd
  set Z := symProj d * ρ * antisymProj d with hZ
  have hZH : Zᴴ = antisymProj d * ρ * symProj d := by
    rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρH, sym_herm, anti_herm,
      Matrix.mul_assoc]
  have dualZ := BenyOreshkov.AQEC.traceNorm_dual Z
  -- the two Gram traces
  have hα : (trace (antisymProj d * ρ)).re =
      (((antisymProj d * Rᴴ)ᴴ * (antisymProj d * Rᴴ)).trace).re := by
    rw [gram_proj _ R anti_herm anti_idem, hR]
  have hsum : (trace (symProj d * ρ)).re = 1 - (trace (antisymProj d * ρ)).re := by
    have : trace (symProj d * ρ) + trace (antisymProj d * ρ) = 1 := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, sym_add_anti, Matrix.one_mul, htr]
    have h := congrArg Complex.re this
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have hα0 : 0 ≤ (trace (antisymProj d * ρ)).re := by
    rw [hα]; exact trace_gram_nonneg _
  have hβ0 : 0 ≤ 1 - (trace (antisymProj d * ρ)).re := by
    rw [← hsum]
    have : (trace (symProj d * ρ)).re =
        (((symProj d * Rᴴ)ᴴ * (symProj d * Rᴴ)).trace).re := by
      rw [gram_proj _ R sym_herm sym_idem, hR]
    rw [this]; exact trace_gram_nonneg _
  have hκ0 : 0 ≤ WildeQIT.traceNorm Z := by
    obtain ⟨U, _, hU⟩ := dualZ.1.1
    rw [hU]; exact norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · -- part 1
    have dualY := BenyOreshkov.AQEC.traceNorm_dual (ptrB ρ - ptrA ρ)
    obtain ⟨U, hU, hUe⟩ := dualY.1.1
    have hK := kron_unitary U hU
    have hKs : (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ ∈ Matrix.unitaryGroup (d × d) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hK
    have e1 : ((ptrB ρ - ptrA ρ) * U).trace =
        2 * ((Z * (U ⊗ₖ (1 : Matrix d d ℂ))).trace + (Zᴴ * (U ⊗ₖ (1 : Matrix d d ℂ))).trace) := by
      rw [Matrix.sub_mul, Matrix.trace_sub, ptrA_eq, trace_ptrB_mul, trace_ptrB_mul,
        ← Matrix.trace_sub, ← Matrix.sub_mul, diff_eq, ← hZ, ← hZH, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add, smul_eq_mul]
    have b1 : ‖(Z * (U ⊗ₖ (1 : Matrix d d ℂ))).trace‖ ≤ WildeQIT.traceNorm Z :=
      dualZ.1.2 ⟨_, hK, rfl⟩
    have b2 : ‖(Zᴴ * (U ⊗ₖ (1 : Matrix d d ℂ))).trace‖ ≤ WildeQIT.traceNorm Z := by
      have := tr_star Z (U ⊗ₖ (1 : Matrix d d ℂ))
      rw [this, norm_star]
      exact dualZ.1.2 ⟨_, hKs, rfl⟩
    have : WildeQIT.traceDist (ptrB ρ) (ptrA ρ) ≤ 4 * WildeQIT.traceNorm Z := by
      unfold WildeQIT.traceDist
      rw [hUe, e1, norm_mul]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      have := norm_add_le ((Z * (U ⊗ₖ (1 : Matrix d d ℂ))).trace)
        ((Zᴴ * (U ⊗ₖ (1 : Matrix d d ℂ))).trace)
      linarith
    linarith
  · -- part 2
    obtain ⟨U, hU, hUe⟩ := dualZ.1.1
    have hU' : Uᴴ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hU
      rwa [Matrix.star_eq_conjTranspose] at this
    have e : (Z * U).trace = ((antisymProj d * Rᴴ)ᴴ * (U * symProj d * Rᴴ)).trace := by
      rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, anti_herm, hR]
      rw [Matrix.trace_mul_comm]
      rw [show U * (symProj d * (Rᴴ * R) * antisymProj d) =
        (U * symProj d * Rᴴ) * (R * antisymProj d) by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
    have g : ((U * symProj d * Rᴴ)ᴴ * (U * symProj d * Rᴴ)).trace.re =
        1 - (trace (antisymProj d * ρ)).re := by
      rw [← hsum]
      have : (U * symProj d * Rᴴ)ᴴ * (U * symProj d * Rᴴ) = R * (symProj d * Rᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, sym_herm]
        calc R * (symProj d * Uᴴ) * (U * symProj d * Rᴴ)
            = R * (symProj d * (Uᴴ * U) * symProj d) * Rᴴ := by
              simp only [Matrix.mul_assoc]
          _ = R * (symProj d * Rᴴ) := by
              rw [hU', Matrix.mul_one, sym_idem, Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm, hR, Matrix.mul_assoc]
    have cs := hs_cs (antisymProj d * Rᴴ) (U * symProj d * Rᴴ)
    rw [← e, ← hα, g, ← hUe] at cs
    exact Real.le_sqrt_of_sq_le cs
  · apply Real.sqrt_le_sqrt
    nlinarith

end QLocalCertLemma8

theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ : Matrix (d × d) (d × d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) :
    let α : ℝ := (trace (antisymProj d * ρ)).re
    let κ : ℝ := WildeQIT.traceNorm (symProj d * ρ * antisymProj d)
    WildeQIT.traceDist (ptrB ρ) (ptrA ρ) / 2 ≤ 2 * κ ∧
      κ ≤ Real.sqrt (α * (1 - α)) ∧ Real.sqrt (α * (1 - α)) ≤ Real.sqrt α :=
  QLocalCertLemma8.main ρ hρ

