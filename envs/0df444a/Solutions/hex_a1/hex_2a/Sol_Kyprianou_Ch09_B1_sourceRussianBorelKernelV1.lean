-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianBorelKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:23:18.136604+00:00
-- url     : https://prove2.me/submissions/e28b1d49-a02f-44c7-9ad1-0996f1ef4457

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.MeasureTheory.Constructions.Pi
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- A Borel extension of the Russian tail payoff to the raw path product
space. The valid-path set need not be measurable: only countably many
fixed dense samples of a path enter the extended payoff. -/
theorem solution (z : ℝ) :
    ∃ H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞, Measurable H ∧
      ∀ (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0)
        (hfr : ∀ t, ContinuousWithinAt f (Ici t) t)
        (hfB : ∀ t, BddAbove (f '' Icc 0 t))
        (a t : ℝ),
      let u := Real.toNNReal t
      let M := max a (sSup (f '' Icc 0 u))
      H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0 := by
  let e : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨R, hRm, hR⟩ := borelInfimumReflectedStateFromDenseSamplesV1 e he 0 le_rfl
  obtain ⟨E, hEm, hE⟩ := borelRightContinuousEvaluationFromDenseSamplesV1 e he
  let A := (ℝ × (ℝ≥0 → ℝ)) × ℝ
  let J : A → ℝ≥0 × (ℕ → ℝ) := fun p => (p.2.toNNReal, fun k => -p.1.2 (e k))
  have hJ : Measurable J := by
    apply measurable_snd.real_toNNReal.prodMk
    exact measurable_pi_lambda _ (fun k => ((measurable_pi_apply (e k)).comp
      (measurable_snd.comp measurable_fst)).neg)
  let M : A → ℝ := fun p => max p.1.1 (R (J p) - E (J p))
  let X : A → ℝ := fun p => -E (J p)
  have hMm : Measurable M := (measurable_fst.comp measurable_fst).max
    ((hRm.comp hJ).sub (hEm.comp hJ))
  have hXm : Measurable X := (hEm.comp hJ).neg
  let H : A → ℝ≥0∞ := fun p => if z < M p - X p then ENNReal.ofReal (Real.exp (M p)) else 0
  have hHm : Measurable H :=
    Measurable.ite (measurableSet_lt measurable_const (hMm.sub hXm))
      (Real.continuous_exp.measurable.comp hMm).ennreal_ofReal measurable_const
  refine ⟨H, hHm, ?_⟩
  intro f hf0 hfr hfB a t u m
  let Y : ℝ≥0 → ℝ := fun b => -f b
  have hYr (b : ℝ≥0) : ContinuousWithinAt Y (Ici b) b := (hfr b).neg
  have hYb (b : ℝ≥0) : BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ b ∧ y = Y s} := by
    obtain ⟨U,hU⟩ := hfB b
    refine ⟨-U, ?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact neg_le_neg (hU ⟨s,⟨bot_le,hs⟩,rfl⟩)
  have hMe : R (J ((a,f),t)) - E (J ((a,f),t)) = sSup (f '' Icc 0 u) := by
    dsimp [J]
    rw [hR Y hYr hYb u, hE Y hYr u]
    unfold reflectAtInf runningInf
    have hN : {y : ℝ | ∃ s : ℝ≥0, s ≤ u ∧ y = Y s} = -(f '' Icc 0 u) := by
      ext y
      change (∃ s : ℝ≥0, s ≤ u ∧ y = -f s) ↔ (-y) ∈ f '' Icc 0 u
      constructor
      · rintro ⟨s,hs,hy⟩
        exact ⟨s,⟨bot_le,hs⟩,by linarith⟩
      · rintro ⟨s,hs,hy⟩
        exact ⟨s,hs.2,by linarith⟩
    have hMp : 0 ≤ sSup (f '' Icc 0 u) := by
      rw [← hf0]
      exact le_csSup (hfB u) ⟨0,⟨bot_le,bot_le⟩,rfl⟩
    rw [hN, Real.sInf_neg, min_neg_neg, max_eq_left hMp]
    ring
  have hXe : X ((a,f),t) = f u := by
    dsimp [X, J]
    rw [hE Y hYr u]
    exact neg_neg _
  have hM' : M ((a,f),t) = m := congrArg (max a) hMe
  simp only [H, hM', hXe]
