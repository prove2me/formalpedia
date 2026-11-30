-- Prove2me | solution 1 for MeasureTheory.contDiffOn_integral_of_locally_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:59:57.247194+00:00
-- url     : https://prove2.me/submissions/046bbbe1-6bc3-4053-862d-1e92e4c9c46d

import Mathlib

open MeasureTheory Filter Topology
open scoped ContDiff


theorem solution {H Y F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set H} (hU : IsOpen U) (g : H → Y → F)
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun z => g z y) U)
    (hmeas : ∀ (k : ℕ), ∀ z ∈ U,
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) μ)
    (hdom : ∀ (k : ℕ), ∀ z ∈ U, ∃ ε > 0, ∃ b : Y → ℝ, Integrable b μ ∧
      ∀ᵐ y ∂μ, ∀ z' ∈ Metric.ball z ε, ‖iteratedFDeriv ℝ k (fun z => g z y) z'‖ ≤ b y) :
    ContDiffOn ℝ ∞ (fun z => ∫ y, g z y ∂μ) U ∧
    (∀ (k : ℕ), ∀ z ∈ U,
      Integrable (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) μ) ∧
    ∀ (k : ℕ), ∀ z ∈ U, iteratedFDeriv ℝ k (fun z => ∫ y, g z y ∂μ) z =
      ∫ y, iteratedFDeriv ℝ k (fun z => g z y) z ∂μ := by
  have hint : ∀ (k : ℕ), ∀ z ∈ U,
      Integrable (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) μ := by
    intro k z hz
    obtain ⟨ε, hε, b, hb, hbd⟩ := hdom k z hz
    exact hb.mono' (hmeas k z hz) (hbd.mono fun y hy => hy z (Metric.mem_ball_self hε))
  have hderiv : ∀ y, ∀ (k : ℕ), ∀ z ∈ U,
      HasFDerivAt (fun z => iteratedFDeriv ℝ k (fun z => g z y) z)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) F)
          (iteratedFDeriv ℝ (k + 1) (fun z => g z y) z)) z := by
    intro y k z hz
    have hca : ContDiffAt ℝ ∞ (fun z => g z y) z := (hsmooth y).contDiffAt (hU.mem_nhds hz)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun z => g z y)) z :=
      hca.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)
    have := hd.hasFDerivAt
    rw [fderiv_iteratedFDeriv] at this
    exact this
  set P : H → FormalMultilinearSeries ℝ H F :=
    fun z k => ∫ y, iteratedFDeriv ℝ k (fun z => g z y) z ∂μ with hPdef
  have hP : ∀ (k : ℕ), ∀ z ∈ U, HasFDerivAt (fun z => P z k)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) F) (P z (k + 1))) z := by
    intro k z hz
    obtain ⟨ε, hε, b, hb, hbd⟩ := hdom (k + 1) z hz
    obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hU z hz
    set r := min ε ε' with hr
    have hr0 : 0 < r := lt_min hε hε'
    have hsub : Metric.ball z r ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hball
    have hsub' : Metric.ball z r ⊆ Metric.ball z ε := Metric.ball_subset_ball (min_le_left _ _)
    have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ)
      (F := fun z y => iteratedFDeriv ℝ k (fun z => g z y) z)
      (F' := fun z y => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) F)
          (iteratedFDeriv ℝ (k + 1) (fun z => g z y) z))
      (x₀ := z) (bound := b) (s := Metric.ball z r) (Metric.ball_mem_nhds z hr0)
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun z' hz' => hmeas k z' hz')
      (hint k z hz)
      ((LinearIsometryEquiv.continuous _).comp_aestronglyMeasurable (hmeas (k + 1) z hz))
      (hbd.mono fun y hy z' hz' => by
        rw [LinearIsometryEquiv.norm_map]; exact hy z' (hsub' hz'))
      hb
      (Filter.Eventually.of_forall fun y z' hz' => hderiv y k z' (hsub hz'))
    have hcomm : ∫ y, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) F)
          (iteratedFDeriv ℝ (k + 1) (fun z => g z y) z) ∂μ =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) F) (P z (k + 1)) :=
      by
      simp only [hPdef]
      exact LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
        (E := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => H) F)
        (F := H →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => H) F)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) F).toLinearIsometry (fun y => iteratedFDeriv ℝ (k + 1) (fun z => g z y) z)
    rw [hcomm] at key
    exact key
  have hTaylor : HasFTaylorSeriesUpToOn ∞ (fun z => ∫ y, g z y ∂μ) P U := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have h1 : (P z 0).curry0 = (P z 0) 0 := rfl
      rw [h1, hPdef, ContinuousMultilinearMap.integral_apply (hint 0 z hz)]
      simp
    · intro m _ z hz
      exact (hP m z hz).hasFDerivWithinAt
    · intro m _
      exact fun z hz => (hP m z hz).continuousAt.continuousWithinAt
  refine ⟨hTaylor.contDiffOn, hint, ?_⟩
  intro k z hz
  have := hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k)
    (by exact_mod_cast le_top) hU.uniqueDiffOn hz
  rw [← iteratedFDerivWithin_of_isOpen k hU hz, ← this]

