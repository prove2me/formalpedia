-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.deterministicLastExit_survivalKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:36.934537+00:00
-- url     : https://prove2.me/submissions/fe2d3638-eafb-43c2-a6ef-17de3f543da6

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_52.hex_12.Thm_Kyprianou_Ch08_StageB_deterministicReserveFuturePathProductV1
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (y : ℝ) :
    let g := fun x => P {w | NeverNegative A.X x w}
    Measurable g ∧ (∀ x < 0, g x = 0) ∧
    ∀ t : ℝ≥0, P {w | lastExitShifted A.X y w ≤ (t : WithTop ℝ≥0)} =
      ∫⁻ w, g (y + A.X t w) ∂P := by
  classical
  intro g
  obtain ⟨S,hSC,hSD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ : Countable S := hSC.to_subtype
  let I := {u : S // 0 < u.1}
  let T : Set (ℝ × (ℝ≥0 → ℝ)) := {z | ∀ j : I, 0 ≤ z.1 + z.2 j.1.1}
  let J : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := T.indicator 1
  let Z : Ω → (ℝ≥0 → ℝ) := fun w s => A.X s w
  have hXm (s : ℝ≥0) : Measurable (A.X s) :=
    (A.adapted s).mono (F.le s) le_rfl
  have hZm : Measurable Z := measurable_pi_lambda _ hXm
  have hTm : MeasurableSet T := by
    rw [show T = ⋂ j : I, {z : ℝ × (ℝ≥0 → ℝ) | 0 ≤ z.1 + z.2 j.1.1} by ext z; simp [T]]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const (measurable_fst.add ((measurable_pi_apply _).comp measurable_snd))
  have hJm : Measurable J := measurable_one.indicator hTm
  have hSec (x : ℝ) : (∫⁻ z, J (x,z) ∂P.map Z) = g x := by
    have hJx : Measurable (fun z : ℝ≥0 → ℝ => J (x,z)) :=
      hJm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hJx hZm]
    have heq : (fun w => (x,Z w)) ⁻¹' T = {w | NeverNegative A.X x w} := by
      ext w
      exact (neverNegative_iff_densePositiveV1 A.X x w S hSD (A.rightCont w)).symm
    have hP : MeasurableSet ((fun w => (x,Z w)) ⁻¹' T) := (measurable_const.prodMk hZm) hTm
    change (∫⁻ w, T.indicator 1 (x,Z w) ∂P) = _
    simp_rw [← indicator_comp_right]
    change (∫⁻ w, ((fun w => (x,Z w)) ⁻¹' T).indicator (fun _ : Ω => (1 : ℝ≥0∞)) w ∂P) = _
    rw [lintegral_indicator hP, lintegral_const, one_mul, Measure.restrict_apply_univ, heq]
  have hg : Measurable g := by
    have h := hJm.lintegral_prod_right' (ν := P.map Z)
    simpa only [show (fun x => ∫⁻ z, J (x,z) ∂P.map Z) = g from funext hSec] using h
  refine ⟨hg, ?_, ?_⟩
  · intro x hx
    have heq : {w | NeverNegative A.X x w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hrc : Tendsto (fun s => A.X s w) (𝓝[>] (0 : ℝ≥0)) (𝓝 (0 : ℝ)) := by
        have hc := (A.rightCont w 0).mono Ioi_subset_Ici_self
        simpa only [ContinuousWithinAt, A.X_zero] using hc
      have hh : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), x + A.X s w < 0 := by
        have ht := hrc.const_add x
        simpa only [add_zero] using ht.eventually (Iio_mem_nhds (show x+0 < 0 by simpa only [add_zero] using hx))
      obtain ⟨s, hlt, hs⟩ := (hh.and self_mem_nhdsWithin).exists
      exact (not_lt_of_ge (hw s hs)) hlt
    change P {w | NeverNegative A.X x w} = 0
    rw [heq, measure_empty]
  · intro t
    let H := fun w => y + A.X t w
    let Y := fun w s => A.X (t+s) w - A.X t w
    have hHm : Measurable H := measurable_const.add (hXm t)
    have hYm : Measurable Y := measurable_pi_lambda _ fun s => (hXm _).sub (hXm _)
    have hShift (w : Ω) (s : ℝ≥0) :
        ContinuousWithinAt (fun u => Y w u) (Ici s) s := by
      refine ((A.rightCont w (t+s)).comp
        (continuous_const.add continuous_id).continuousWithinAt (fun u hu => ?_)).sub continuousWithinAt_const
      exact (show t+s ≤ t+u from add_le_add_right hu t)
    have heq : {w | lastExitShifted A.X y w ≤ (t : WithTop ℝ≥0)} =
        (fun w => (H w,Y w)) ⁻¹' T := by
      ext w
      rw [mem_ofPred_eq, lastExitShifted_le_iff_futureNonnegativeV1]
      have hN := neverNegative_iff_densePositiveV1
        (fun s w => Y w s) (H w) w S hSD (hShift w)
      unfold NeverNegative at hN
      have hYeq (s : ℝ≥0) : H w + Y w s = y + A.X (t+s) w := by
        dsimp [H,Y]
        ring
      simpa only [T, mem_preimage, mem_ofPred_eq, hYeq] using hN
    have hP := deterministicReserveFuturePathProductV1 P F A t y
    calc
      _ = (P.map H).prod (P.map Z) T := by
        rw [heq, ← Measure.map_apply (hHm.prodMk hYm) hTm, hP]
      _ = ∫⁻ u, J u ∂(P.map H).prod (P.map Z) := by
        rw [lintegral_indicator hTm]
        change _ = ∫⁻ u in T, (1 : ℝ≥0∞) ∂(P.map H).prod (P.map Z)
        rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      _ = ∫⁻ x, g x ∂P.map H := by
        rw [lintegral_prod _ hJm.aemeasurable]
        simp_rw [hSec]
      _ = _ := lintegral_map hg hHm
