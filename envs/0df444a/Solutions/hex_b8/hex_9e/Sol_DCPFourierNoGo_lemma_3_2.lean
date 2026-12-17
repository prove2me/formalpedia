-- Prove2me | solution 1 for DCPFourierNoGo.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:11:14.165834+00:00
-- url     : https://prove2.me/submissions/4ffeeb47-6ae2-4f40-b6c7-e4e94ebab522

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage
import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts

open DCPFourierNoGo
open ShadowTomography.QuantumLB
open Matrix
open scoped ComplexOrder

/-- For real weights `l` summing to zero and coefficients `c ∈ [0,1]`,
`|∑ lᵢ cᵢ| ≤ ½ ∑ |lᵢ|`. -/
private lemma abs_sum_mul_le_half {ι : Type} [Fintype ι] (l c : ι → ℝ) (hl : ∑ i, l i = 0)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) :
    |∑ i, l i * c i| ≤ (1 / 2) * ∑ i, |l i| := by
  rw [abs_le]
  constructor
  · have h : ∀ i, (l i - |l i|) / 2 ≤ l i * c i := by
      intro i
      rcases le_or_gt 0 (l i) with h | h
      · rw [abs_of_nonneg h]; simp only [sub_self, zero_div]; exact mul_nonneg h (hc0 i)
      · rw [abs_of_neg h]; nlinarith [hc0 i, hc1 i]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hl] at hs
    linarith
  · have h : ∀ i, l i * c i ≤ (l i + |l i|) / 2 := by
      intro i
      rcases le_or_gt 0 (l i) with h | h
      · rw [abs_of_nonneg h]; nlinarith [hc0 i, hc1 i]
      · rw [abs_of_neg h]; simp only [add_neg_cancel, zero_div]; nlinarith [hc0 i]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
    rw [← Finset.sum_div, Finset.sum_add_distrib, hl] at hs
    linarith

/-- An effect `0 ≤ M ≤ 1` paired with a traceless Hermitian `X`:
`|Re tr(M X)| ≤ ½ ∑ |λᵢ(X)|`. -/
private lemma abs_re_trace_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (M X : Matrix ι ι ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    |(M * X).trace.re| ≤ (1 / 2) * ∑ i, |hX.eigenvalues i| := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hX.eigenvalues) with hD
  have hspec : X = U * D * star U := by
    have := hX.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  set N : Matrix ι ι ℂ := star U * M * U with hN
  have htrace : (M * X).trace = ∑ i, N i i * (hX.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    have : M * (U * D * star U) = (M * U * D) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    have : star U * (M * U * D) = N * D := by
      simp only [hN, Matrix.mul_assoc]
    rw [this, hD]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hNpsd : N.PosSemidef := by
    have := hM.conjTranspose_mul_mul_same U
    simpa [hN, Matrix.star_eq_conjTranspose] using this
  have hN1psd : (1 - N).PosSemidef := by
    have := hM1.conjTranspose_mul_mul_same U
    have h1 : Uᴴ * (1 - M) * U = 1 - N := by
      rw [hN, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hUU]
    rwa [h1] at this
  have hc0 : ∀ i, 0 ≤ (N i i).re := by
    intro i
    have := hNpsd.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  have hc1 : ∀ i, (N i i).re ≤ 1 := by
    intro i
    have := hN1psd.diag_nonneg (i := i)
    have h2 := (Complex.nonneg_iff.mp this).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h2
    linarith
  have hsum : ∑ i, hX.eigenvalues i = 0 := by
    have := hX.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h2 := congrArg Complex.re this
    simpa using h2.symm
  have hre : (M * X).trace.re = ∑ i, hX.eigenvalues i * (N i i).re := by
    rw [htrace, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.mul_re]
    simp [mul_comm]
  rw [hre]
  exact abs_sum_mul_le_half _ _ hsum hc0 hc1

/-- **Lemma 3.2** (distinguishing advantage is bounded by trace distance;
arXiv:2609.40062v1, p. 7). For any two quantum states `ρ, σ` on a finite-dimensional system and
any (even unbounded) algorithm, modelled as a POVM `P` with a finite output space `U`, the
distinguishing advantage of Definition 3.1 is at most `½‖ρ − σ‖₁`. -/
theorem solution {ι U : Type} [Fintype ι] [DecidableEq ι] [Fintype U]
    (ρ σ : Matrix ι ι ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (P : POVM U ι) :
    advantage P ρ σ ≤ (1 / 2 : ℝ) * WildeQIT.traceNorm (ρ - σ) := by
  classical
  have hX : (ρ - σ).IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  have htr : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρ.2, hσ.2, sub_self]
  have hnorm := (CliffordCert.Optimal.Tools.hermitian_norm_facts (ρ - σ) hX).1
  rw [hnorm]
  unfold advantage
  apply Finset.sup'_le
  intro Φ _
  have hM : (∑ ω ∈ Finset.univ.filter (fun u => Φ u = true), P.op ω).PosSemidef :=
    Matrix.posSemidef_sum _ (fun ω _ => P.positive ω)
  have hM1 : (1 - ∑ ω ∈ Finset.univ.filter (fun u => Φ u = true), P.op ω).PosSemidef := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => Φ u = true) P.op
    rw [P.complete] at hsplit
    have : 1 - ∑ ω ∈ Finset.univ.filter (fun u => Φ u = true), P.op ω =
        ∑ ω ∈ Finset.univ.filter (fun u => ¬ (Φ u = true)), P.op ω := by
      rw [← hsplit]; abel
    rw [this]
    exact Matrix.posSemidef_sum _ (fun ω _ => P.positive ω)
  have key := abs_re_trace_mul_le _ (ρ - σ) hM hM1 hX htr
  have hdiff : P.prob ρ (fun u => Φ u = true) - P.prob σ (fun u => Φ u = true) =
      ((∑ ω ∈ Finset.univ.filter (fun u => Φ u = true), P.op ω) * (ρ - σ)).trace.re := by
    unfold POVM.prob

    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr (by ext u; simp) (fun ω _ => ?_)
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [hdiff]
  exact key
