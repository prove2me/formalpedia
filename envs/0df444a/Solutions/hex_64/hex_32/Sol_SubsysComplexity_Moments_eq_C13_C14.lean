-- Prove2me | solution 1 for SubsysComplexity.Moments.eq_C13_C14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:38:15.832744+00:00
-- url     : https://prove2.me/submissions/d7f7bf41-8cca-488e-b4db-f5810447f7d0

import Mathlib
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6

noncomputable section

open SubsysComplexity.Moments
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-- `Re Tr(P B) ≥ 0` for positive semidefinite `P`, `B`. -/
private lemma re_trace_mul_psd {ι : Type} [Fintype ι] [DecidableEq ι] {P B : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (P * B).trace.re := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have e : (Matrix.vecMulVec (v i) (star (v i)) * B).trace = star (v i) ⬝ᵥ (B *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact (Complex.nonneg_iff.1 (hB.dotProduct_mulVec_nonneg _)).1

/-- The trace-norm bound `‖Tr(M U)‖ ≤ ‖M‖₁` for unitary `U`. -/
private lemma tn_ge {ι : Type} [Fintype ι] [DecidableEq ι] (M U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖(M * U).trace‖ ≤ traceNorm M :=
  (WildeQIT.DiamondDist.property_9_1_6 M).2 ⟨U, hU, rfl⟩

section Conj

variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)

/-- `U diag(d) U†`. -/
private def conjD (d : ι → ℝ) : Matrix ι ι ℂ :=
  U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star U

private lemma conjD_mul (hU : star U * U = 1) (d e : ι → ℝ) :
    conjD U d * conjD U e = conjD U (fun i => d i * e i) := by
  unfold conjD
  rw [show U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U * (U * diagonal (fun i => ((e i : ℝ) : ℂ)) * star U)
      = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * (star U * U) * diagonal (fun i => ((e i : ℝ) : ℂ)) * star U by
        simp only [Matrix.mul_assoc]]
  rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  congr 3
  funext i; push_cast; ring

private lemma conjD_sub (d e : ι → ℝ) :
    conjD U d - conjD U e = conjD U (fun i => d i - e i) := by
  unfold conjD
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 3
  funext i; push_cast; ring

private lemma conjD_add (d e : ι → ℝ) :
    conjD U d + conjD U e = conjD U (fun i => d i + e i) := by
  unfold conjD
  rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 3
  funext i; push_cast; ring

private lemma conjD_zero : conjD U (fun _ => 0) = 0 := by
  unfold conjD; simp

private lemma conjD_star (d : ι → ℝ) : star (conjD U d) = conjD U d := by
  unfold conjD
  rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  congr 2
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp

private lemma conjD_psd (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) : (conjD U d).PosSemidef := by
  unfold conjD
  have h : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by rw [Pi.zero_apply]; exact Complex.zero_le_real.mpr (hd i))
  have := h.mul_mul_conjTranspose_same U
  simpa [Matrix.star_eq_conjTranspose] using this

end Conj

private lemma conjD_trace {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : star U * U = 1) (d : ι → ℝ) :
    (conjD U d).trace = ∑ i, ((d i : ℝ) : ℂ) := by
  unfold conjD
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

theorem solution {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (hdim : Fintype.card ιB ≤ Fintype.card ιA)
    (φ : EuclideanSpace ℂ (ιA × ιB)) (hφ : ‖φ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) (δ : ℝ) :
    let ρ := ptraceB (pureProj φ)
    (δ ≤ 1 → traceDistance ρ σ ≤ δ → (1 - δ) ^ 2 ≤ fidelity ρ σ) ∧
    ((1 - δ) ^ 2 ≤ fidelity ρ σ → (1 - δ) ^ 2 ≤ (Fintype.card ιB : ℝ) * overlap ρ σ) ∧
    fidelity ρ σ ≤ ((CFC.sqrt ρ * CFC.sqrt σ).rank : ℝ) * hsNorm (CFC.sqrt ρ * CFC.sqrt σ) ^ 2 ∧
    ((CFC.sqrt ρ * CFC.sqrt σ).rank : ℝ) * hsNorm (CFC.sqrt ρ * CFC.sqrt σ) ^ 2 ≤
      (Fintype.card ιB : ℝ) * overlap ρ σ := by
  intro ρ
  -- the reduced state as `M M†`
  set M : Matrix ιA ιB ℂ := fun a b => φ (a, b) with hMdef
  have hρM : ρ = M * Mᴴ := by
    ext a a'
    simp only [ρ, ptraceB, pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply, hMdef]
    rfl
  have hρpsd : ρ.PosSemidef := by rw [hρM]; exact Matrix.posSemidef_self_mul_conjTranspose M
  have hρtr : ρ.trace = 1 := by
    have h1 : ‖φ‖ ^ 2 = 1 := by rw [hφ]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    have hp : ∀ p : ιA × ιB, φ p * (starRingEnd ℂ) (φ p) = ((‖φ p‖ ^ 2 : ℝ) : ℂ) := by
      intro p; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    show ∑ a, ∑ b, φ (a, b) * (starRingEnd ℂ) (φ (a, b)) = 1
    rw [← Fintype.sum_prod_type (f := fun p => φ p * (starRingEnd ℂ) (φ p))]
    simp only [hp]
    rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
  have hρ0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρpsd
  have hσ0 : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.mpr hσ.1
  set A := CFC.sqrt ρ with hAdef
  set B := CFC.sqrt σ with hBdef
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hAA : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ0
  have hBB : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ0
  have hAH : Aᴴ = A := hA.isHermitian
  have hBH : Bᴴ = B := hB.isHermitian
  set X := A * B with hXdef
  have hXH : Xᴴ = B * A := by rw [hXdef, Matrix.conjTranspose_mul, hAH, hBH]
  have hXX : (Xᴴ * X).trace = (ρ * σ).trace := by
    rw [hXH, hXdef, show B * A * (A * B) = B * (A * A) * B by simp only [Matrix.mul_assoc], hAA,
      Matrix.trace_mul_cycle, hBB, Matrix.trace_mul_comm]
  have hov0 : 0 ≤ overlap ρ σ := re_trace_mul_psd hρpsd hσ.1
  have hhs : hsNorm X ^ 2 = overlap ρ σ := by
    unfold hsNorm overlap
    rw [Real.sq_sqrt (by rw [hXX]; exact hov0), hXX]
  have hrank : (X.rank : ℝ) ≤ Fintype.card ιB := by
    have h1 : X.rank ≤ A.rank := Matrix.rank_mul_le_left A B
    have h2 : A.rank = ρ.rank := by
      rw [← Matrix.rank_conjTranspose_mul_self A, hAH, hAA]
    have h3 : ρ.rank = M.rank := by rw [hρM, Matrix.rank_self_mul_conjTranspose]
    have h4 : M.rank ≤ Fintype.card ιB := Matrix.rank_le_card_width M
    exact_mod_cast h1.trans (h2 ▸ h3 ▸ h4)
  have part4 : (X.rank : ℝ) * hsNorm X ^ 2 ≤ (Fintype.card ιB : ℝ) * overlap ρ σ := by
    rw [hhs]; exact mul_le_mul_of_nonneg_right hrank hov0
  -- part 3: Cauchy–Schwarz on the singular values
  have part3 : fidelity ρ σ ≤ (X.rank : ℝ) * hsNorm X ^ 2 := by
    have hY0 : 0 ≤ Xᴴ * X := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self X)
    set T := CFC.sqrt (Xᴴ * X) with hTdef
    have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hTT : T * T = Xᴴ * X := CFC.sqrt_mul_sqrt_self _ hY0
    have hTH : T.IsHermitian := hT.isHermitian
    set μ := hTH.eigenvalues with hμ
    have hμ0 : ∀ i, 0 ≤ μ i := hT.eigenvalues_nonneg
    set U : Matrix ιA ιA ℂ := (hTH.eigenvectorUnitary : Matrix ιA ιA ℂ) with hU
    have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hTH.eigenvectorUnitary.2
    have hspec : T = conjD U μ := by
      have := hTH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    have htn : traceNorm X = ∑ i, μ i := by
      show T.trace.re = _
      rw [hTH.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have hsq : hsNorm X ^ 2 = ∑ i, μ i ^ 2 := by
      unfold hsNorm
      rw [Real.sq_sqrt (by rw [hXX]; exact hov0), ← hTT, hspec, conjD_mul U hUU, conjD_trace U hUU,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq]
    have hrk : X.rank = Fintype.card {i // μ i ≠ 0} := by
      rw [← Matrix.rank_conjTranspose_mul_self X, ← hTT,
        show T * T = Tᴴ * T by rw [hTH.eq], Matrix.rank_conjTranspose_mul_self,
        hTH.rank_eq_card_non_zero_eigs]
    unfold fidelity
    rw [show traceNorm (CFC.sqrt ρ * CFC.sqrt σ) = traceNorm X from rfl, htn, hsq, hrk,
      Fintype.card_subtype]
    rw [← Finset.sum_filter_ne_zero]
    calc (∑ i ∈ Finset.univ.filter (fun i => μ i ≠ 0), μ i) ^ 2
        ≤ ((Finset.univ.filter (fun i => μ i ≠ 0)).card : ℝ) *
            ∑ i ∈ Finset.univ.filter (fun i => μ i ≠ 0), μ i ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((Finset.univ.filter (fun i => μ i ≠ 0)).card : ℝ) * ∑ i, μ i ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => sq_nonneg _)
  -- part 1: the Powers–Størmer inequality
  have part1 : δ ≤ 1 → traceDistance ρ σ ≤ δ → (1 - δ) ^ 2 ≤ fidelity ρ σ := by
    intro hδ1 hD
    set C := A - B with hCdef
    have hCH : C.IsHermitian := hA.isHermitian.sub hB.isHermitian
    set c := hCH.eigenvalues with hc
    set U : Matrix ιA ιA ℂ := (hCH.eigenvectorUnitary : Matrix ιA ιA ℂ) with hU
    have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hCH.eigenvectorUnitary.2
    have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hCH.eigenvectorUnitary.2
    have hspec : C = conjD U c := by
      have := hCH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    set P := conjD U (fun i => max (c i) 0) with hPdef
    set Q := conjD U (fun i => max (-c i) 0) with hQdef
    set S := conjD U (fun i => if 0 < c i then 1 else -1) with hSdef
    have hP : P.PosSemidef := conjD_psd U _ (fun i => le_max_right _ _)
    have hQ : Q.PosSemidef := conjD_psd U _ (fun i => le_max_right _ _)
    have hPQ : P - Q = C := by
      rw [hPdef, hQdef, conjD_sub, hspec]
      congr 1; funext i
      rcases le_or_gt (c i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
    have hSC : S * C = P + Q := by
      rw [hspec, hSdef, conjD_mul U hUU, hPdef, hQdef, conjD_add]
      congr 1; funext i
      by_cases h : 0 < c i
      · rw [if_pos h, max_eq_left h.le, max_eq_right (by linarith)]; ring
      · have h' : c i ≤ 0 := not_lt.mp h
        rw [if_neg h, max_eq_right h', max_eq_left (by linarith)]; ring
    have hCS : C * S = P + Q := by
      rw [hspec, hSdef, conjD_mul U hUU, hPdef, hQdef, conjD_add]
      congr 1; funext i
      by_cases h : 0 < c i
      · rw [if_pos h, max_eq_left h.le, max_eq_right (by linarith)]; ring
      · have h' : c i ≤ 0 := not_lt.mp h
        rw [if_neg h, max_eq_right h', max_eq_left (by linarith)]; ring
    have hPQ0 : P * Q = 0 := by
      rw [hPdef, hQdef, conjD_mul U hUU, ← conjD_zero U]
      congr 1; funext i
      rcases le_or_gt (c i) 0 with h | h
      · rw [max_eq_right h]; ring
      · rw [max_eq_right (by linarith : -c i ≤ 0)]; ring
    have hQP0 : Q * P = 0 := by
      rw [hPdef, hQdef, conjD_mul U hUU, ← conjD_zero U]
      congr 1; funext i
      rcases le_or_gt (c i) 0 with h | h
      · rw [max_eq_right h]; ring
      · rw [max_eq_right (by linarith : -c i ≤ 0)]; ring
    have hSU : S ∈ Matrix.unitaryGroup ιA ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      rw [hSdef, conjD_star, conjD_mul U hUU]
      have : (fun i => (if 0 < c i then (1 : ℝ) else -1) * (if 0 < c i then 1 else -1)) =
          fun _ => (1 : ℝ) := by
        funext i; split_ifs <;> ring
      rw [this]
      show U * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * star U = 1
      rw [show (Matrix.diagonal fun _ => ((1 : ℝ) : ℂ)) = (1 : Matrix ιA ιA ℂ) by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply], Matrix.mul_one, hUU']
    -- the trace identities
    have e1 : ρ - σ = C * A + B * C := by
      rw [← hAA, ← hBB, hCdef]; noncomm_ring
    have e2 : (S * (ρ - σ)).trace = ((P + Q) * (A + B)).trace := by
      rw [e1, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hSC,
        show (S * (B * C)).trace = (C * S * B).trace by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm], hCS,
        ← Matrix.trace_add, ← Matrix.mul_add]
    have e3 : (P + Q) * (A + B) = P * P + Q * Q + (2 : ℂ) • (P * B) + (2 : ℂ) • (Q * A) := by
      have hA' : A = P - Q + B := by rw [hPQ, hCdef]; abel
      have hB' : B = A - (P - Q) := by rw [hPQ, hCdef]; abel
      have h1 : P * A = P * P + P * B := by
        rw [hA', Matrix.mul_add, Matrix.mul_sub, hPQ0, sub_zero]
      have h2 : Q * B = Q * A + Q * Q := by
        rw [hB', Matrix.mul_sub, Matrix.mul_sub, hQP0]; abel
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, two_smul, two_smul]; abel
    have e4 : (C * C).trace = (P * P).trace + (Q * Q).trace := by
      have : (P - Q) * (P - Q) = P * P + Q * Q := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPQ0, hQP0]; abel
      rw [← hPQ, this, Matrix.trace_add]
    have e5 : (C * C).trace = ρ.trace + σ.trace - 2 * (A * B).trace := by
      have : C * C = A * A + B * B - A * B - B * A := by rw [hCdef]; noncomm_ring
      rw [this, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hAA, hBB,
        Matrix.trace_mul_comm B A]
      ring
    have hre1 : (C * C).trace.re ≤ (S * (ρ - σ)).trace.re := by
      rw [e2, e3, e4, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul]
      have h1 := re_trace_mul_psd hP hB
      have h2 := re_trace_mul_psd hQ hA
      simp only [Complex.add_re, smul_eq_mul, Complex.mul_re]
      norm_num
      linarith
    have hre2 : (S * (ρ - σ)).trace.re ≤ traceNorm (ρ - σ) := by
      have := tn_ge (ρ - σ) S hSU
      rw [Matrix.trace_mul_comm] at this
      exact (Complex.re_le_norm _).trans this
    have hCC : (C * C).trace.re = 2 - 2 * (A * B).trace.re := by
      rw [e5, hρtr, hσ.2]
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re]
      norm_num
    have hAB : 1 - δ ≤ (A * B).trace.re := by
      unfold traceDistance at hD
      linarith
    have htnAB : (A * B).trace.re ≤ traceNorm (A * B) := by
      have := tn_ge (A * B) 1 (one_mem _)
      rw [Matrix.mul_one] at this
      exact (Complex.re_le_norm _).trans this
    have h0 : 0 ≤ 1 - δ := by linarith
    show (1 - δ) ^ 2 ≤ traceNorm (A * B) ^ 2
    exact pow_le_pow_left₀ h0 (hAB.trans htnAB) 2
  refine ⟨part1, fun h => h.trans (part3.trans part4), part3, part4⟩
