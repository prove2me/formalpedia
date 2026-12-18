-- Prove2me | solution 1 for QChanStein.weighted_score_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:07:48.496649+00:00
-- url     : https://prove2.me/submissions/af0da1f6-b7fa-4ffe-be28-0a2cbe4e0785
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing
import Theorems.hex_13.hex_66.Thm_QChanStein_iid_domination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

open QChanStein RegChannelRenyi

private lemma psd_trace_mul_re_nonneg {d : Type} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  HermitianMat.inner_ge_zero (A := ⟨A, hA.1⟩) (B := ⟨B, hB.1⟩)
    (HermitianMat.zero_le_iff.mpr hA) (HermitianMat.zero_le_iff.mpr hB)

private lemma choiAB_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {C : MatrixMap a b ℂ} (hC : IsCPTP C) : (choiAB C).PosSemidef := by
  have hc : (choi C).PosSemidef := (MatrixMap.choi_PSD_iff_CP_map C).mp hC.1
  exact hc.submatrix Prod.swap

private lemma prodChoi_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} {C : Fin n → MatrixMap a b ℂ} (hC : ∀ i, IsCPTP (C i)) :
    (prodChoi C).PosSemidef := by
  have hpi : (Matrix.piProd fun i : Fin n => choiAB (C i)).PosSemidef :=
    Matrix.PosSemidef.piProd fun i => choiAB_posSemidef (hC i)
  exact hpi.submatrix (fun p : Idx a b n => fun i => (p.1 i, p.2 i))

private lemma ptraceB_choiAB {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {C : MatrixMap a b ℂ} (hC : IsCPTP C) : ptraceB (choiAB C) = 1 := by
  have htp : (choi C).traceLeft = 1 := (MatrixMap.IsTracePreserving_iff_trace_choi C).mp hC.2
  ext i j
  have hij := congrFun₂ htp i j
  simpa [ptraceB, choiAB, Matrix.traceLeft] using hij

private lemma ptraceB_choiPow {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {C : MatrixMap a b ℂ} (hC : IsCPTP C) (n : ℕ) : ptraceB (choiPow C n) = 1 := by
  ext p q
  simp only [ptraceB, choiPow, prodChoi, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i k => choiAB C (p i, k) (q i, k))]
  have h1 : ∀ i, ∑ k : b, choiAB C (p i, k) (q i, k) = (1 : Matrix a a ℂ) (p i) (q i) := by
    intro i
    have := congrFun₂ (ptraceB_choiAB hC) (p i) (q i)
    simpa [ptraceB] using this
  simp_rw [h1, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have : ∃ i, p i ≠ q i := by
      by_contra h
      push Not at h
      exact hpq (funext h)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), if_neg hpq]

private lemma trace_kron_one_mul {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ : Matrix α α ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    ((σ ⊗ₖ (1 : Matrix β β ℂ)) * X).trace = (σ * ptraceB X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ptraceB, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

private lemma delta_nonneg {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (n : ℕ) (l : ℝ) (hl : 0 < l) :
    0 ≤ Delta n l N M := by
  unfold Delta
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro s ⟨σ, T, hσH, hσtr, hT, hTle, rfl⟩
    have hNpsd : (choiPow N n).PosSemidef := prodChoi_posSemidef (fun _ => hN)
    have hMpsd : (choiPow M n).PosSemidef := prodChoi_posSemidef (fun _ => hM)
    have h1 : 0 ≤ (T * choiPow M n).trace.re := psd_trace_mul_re_nonneg hT hMpsd
    have h2 : 0 ≤ ((σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ) - T) * choiPow N n).trace.re :=
      psd_trace_mul_re_nonneg hTle hNpsd
    have hexp1 : (T * (choiPow N n - l • choiPow M n)).trace.re =
        (T * choiPow N n).trace.re - l * (T * choiPow M n).trace.re := by
      simp [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul]
    have hexp2 : ((σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ) - T) * choiPow N n).trace.re =
        ((σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ)) * choiPow N n).trace.re -
          (T * choiPow N n).trace.re := by
      simp [Matrix.sub_mul, Matrix.trace_sub]
    have htr1 : ((σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ)) * choiPow N n).trace = 1 := by
      rw [trace_kron_one_mul, ptraceB_choiPow hN n, Matrix.mul_one, hσtr]
    have htr1_re : ((σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ)) * choiPow N n).trace.re = 1 := by
      rw [htr1]; simp
    linarith [mul_nonneg hl.le h1]
  · refine ⟨(Fintype.card (Fin n → a) : ℝ)⁻¹ • (1 : Matrix (Fin n → a) (Fin n → a) ℂ),
        0, ?_, ?_, Matrix.PosSemidef.zero, ?_, by simp⟩
    · exact (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin n → a) : ℝ)⁻¹)).1
    · simp [Matrix.trace_smul, Matrix.trace_one]
    · rw [sub_zero]
      exact (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin n → a) : ℝ)⁻¹)).kronecker
        Matrix.PosSemidef.one

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (hl : 0 < l) :
    ∀ T ∈ genTesters a b n,
      accProb N n T.1 ≤ l * accProb M n T.1 + (gFactor a b n : ℝ) * Delta n l N M := by
  intro T hT
  obtain ⟨Q, hQmem, hQdom⟩ := iid_domination N M hN hM n hn l hl
  have hQle : (T.1 * Q).trace.re ≤ 1 := by
    have hsub : Kiid a b n ⊆ {X | (T.1 * X).trace.re ≤ 1} := by
      apply convexHull_min
      · rintro X ⟨C, hC, rfl⟩
        simp only [Set.mem_ofPred_eq]
        have htr := hT.2.2 (fun _ => C) (fun _ => hC)
        have hT2C : 0 ≤ (T.2 * choiPow C n).trace.re :=
          psd_trace_mul_re_nonneg hT.2.1 (prodChoi_posSemidef (fun _ => hC))
        have hsum : (T.1 * choiPow C n).trace.re + (T.2 * choiPow C n).trace.re = 1 := by
          have := congrArg Complex.re htr
          simpa [Matrix.add_mul, Matrix.trace_add, choiPow] using this
        linarith
      · intro X hX Y hY c d hc hd hcd
        simp only [Set.mem_ofPred_eq] at hX hY ⊢
        have hlin : (T.1 * (c • X + d • Y)).trace.re =
            c * (T.1 * X).trace.re + d * (T.1 * Y).trace.re := by
          simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
        rw [hlin]
        nlinarith
    exact hsub hQmem
  have hnonneg : 0 ≤ (T.1 * (l • choiPow M n + ((gFactor a b n : ℝ) * Delta n l N M) • Q - choiPow N n)).trace.re :=
    psd_trace_mul_re_nonneg hT.1 hQdom
  have hexp : (T.1 * (l • choiPow M n + ((gFactor a b n : ℝ) * Delta n l N M) • Q - choiPow N n)).trace.re =
      l * accProb M n T.1 + ((gFactor a b n : ℝ) * Delta n l N M) * (T.1 * Q).trace.re - accProb N n T.1 := by
    simp [accProb, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
  have hΔ : 0 ≤ (gFactor a b n : ℝ) * Delta n l N M :=
    mul_nonneg (Nat.cast_nonneg _) (delta_nonneg N M hN hM n l hl)
  nlinarith
