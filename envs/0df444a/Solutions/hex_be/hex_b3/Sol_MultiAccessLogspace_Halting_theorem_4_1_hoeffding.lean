-- Prove2me | solution 1 for MultiAccessLogspace.Halting.theorem_4_1_hoeffding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:13:03.797042+00:00
-- url     : https://prove2.me/submissions/1765ec0e-a4c9-4b8e-9f43-1b6a3dcecc13

import Mathlib

open MeasureTheory ProbabilityTheory Real

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hrange : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hmean : ∀ i, ∫ ω, X i ω ∂P = p)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    P.real {ω | ε < |(∑ i ∈ Finset.range N, X i ω) / N - p|} ≤ 2 * exp (-2 * ε ^ 2 * N) := by
  set Y : ℕ → Ω → ℝ := fun i ω => X i ω - p with hY
  have hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖(1:ℝ) - 0‖₊ / 2) ^ 2) P := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc (μ := P) (hX i).aemeasurable (ae_of_all _ (hrange i))
    simpa [hmean i] using this
  have hc : ((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = (1 / 4 : NNReal) := by
    simp; norm_num
  have hindY : iIndepFun Y P := hind.comp (fun _ x => x - p) (fun _ => by fun_prop)
  have hindY' : iIndepFun (fun i => -Y i) P := hind.comp (fun _ x => -(x - p)) (fun _ => by fun_prop)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hεN : 0 ≤ N * ε := by positivity
  have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := N) hindY (fun i _ => hsub i) hεN
  have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := N) hindY' (fun i _ => (hsub i).neg) hεN
  have hexp : exp (-(N * ε) ^ 2 / (2 * N * (((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ))) =
      exp (-2 * ε ^ 2 * N) := by
    congr 1; rw [hc]; push_cast; field_simp; ring
  rw [hexp] at h1 h2
  have hsumY : ∀ ω, ∑ i ∈ Finset.range N, Y i ω = (∑ i ∈ Finset.range N, X i ω) - N * p := by
    intro ω; simp [hY, Finset.sum_sub_distrib]
  have hincl : {ω | ε < |(∑ i ∈ Finset.range N, X i ω) / N - p|} ⊆
      {ω | N * ε ≤ ∑ i ∈ Finset.range N, Y i ω} ∪
        {ω | N * ε ≤ ∑ i ∈ Finset.range N, (fun i => -Y i) i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have e : (∑ i ∈ Finset.range N, X i ω) / N - p = (∑ i ∈ Finset.range N, Y i ω) / N := by
      rw [hsumY]; field_simp
    rw [e, abs_div, abs_of_pos hNr, lt_div_iff₀ hNr] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases le_or_gt 0 (∑ i ∈ Finset.range N, Y i ω) with h | h
    · left; rw [abs_of_nonneg h] at hω; linarith
    · right; rw [abs_of_neg h] at hω
      have : ∑ x ∈ Finset.range N, (-Y x) ω = -∑ i ∈ Finset.range N, Y i ω := by
        simp [Finset.sum_neg_distrib]
      rw [this]; linarith
  calc P.real {ω | ε < |(∑ i ∈ Finset.range N, X i ω) / N - p|}
      ≤ P.real ({ω | N * ε ≤ ∑ i ∈ Finset.range N, Y i ω} ∪
          {ω | N * ε ≤ ∑ i ∈ Finset.range N, (fun i => -Y i) i ω}) := measureReal_mono hincl
    _ ≤ P.real {ω | N * ε ≤ ∑ i ∈ Finset.range N, Y i ω} +
          P.real {ω | N * ε ≤ ∑ i ∈ Finset.range N, (fun i => -Y i) i ω} := measureReal_union_le _ _
    _ ≤ 2 * exp (-2 * ε ^ 2 * N) := by linarith
