-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.no_fixed_jump_from_stationary_increments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:21.071222+00:00
-- url     : https://prove2.me/submissions/c582977a-5f5a-4489-b4af-a63b4fa5c69d

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type*} [MeasurableSpace D]
    (P Q : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → D → ℝ) (hX : ∀ t, Measurable (X t))
    (hSta : ∀ (s t : ℝ≥0), s ≤ t →
      P.map (fun w => X t w - X s w) = Q.map (X (t-s)))
    (hZero : ∀ᵐ w ∂ Q, X 0 w = 0)
    (hR : ∀ w, Tendsto (fun r => X r w) (𝓝[≥] (0 : ℝ≥0)) (𝓝 (X 0 w)))
    (a : ℝ≥0) (ℓ : D → ℝ) (grid : ℕ → ℝ≥0)
    (hGrid : Tendsto grid atTop (𝓝[<] a)) (hAt : ∀ n, grid n ≤ a)
    (hLeft : ∀ᵐ w ∂ P, Tendsto (fun r => X r w) (𝓝[<] a) (𝓝 (ℓ w))) :
    ∀ᵐ w ∂ P, ℓ w = X a w := by
  let f (n : ℕ) (w : D) := X a w - X (grid n) w
  let g (n : ℕ) (w : D) := X (a-grid n) w
  have hf (n : ℕ) : Measurable (f n) := (hX a).sub (hX (grid n))
  have hg (n : ℕ) : Measurable (g n) := hX _
  have hfL : TendstoInMeasure P f atTop (fun w => X a w - ℓ w) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) ?_
    filter_upwards [hLeft] with w hw
    exact tendsto_const_nhds.sub (hw.comp hGrid)
  have hDecay : Tendsto (fun n => a-grid n) atTop (𝓝[≥] (0 : ℝ≥0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun _ => by simp)⟩
    have H := (tendsto_nhdsWithin_iff.mp hGrid).1
    have h' : Continuous (fun x : ℝ≥0 => a-x) := continuous_const.sub continuous_id
    simpa [Function.comp_def] using (h'.continuousAt.tendsto.comp H)
  have hg0 : TendstoInMeasure Q g atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hg n).aestronglyMeasurable) ?_
    filter_upwards [hZero] with w hw
    simpa only [g,hw,Function.comp_def] using (hR w).comp hDecay
  have hf0 : TendstoInMeasure P f atTop (fun _ => (0 : ℝ)) := by
    intro ε hε
    have hy := hg0 ε hε
    have hEvent : MeasurableSet {r : ℝ | ε ≤ edist r 0} :=
      measurableSet_le measurable_const (continuous_id.edist continuous_const).measurable
    convert hy using 1
    funext n
    have E := congrArg (fun m : Measure ℝ => m {r : ℝ | ε ≤ edist r 0}) (hSta (grid n) a (hAt n))
    rw [Measure.map_apply (hf n) hEvent,Measure.map_apply (hg n) hEvent] at E
    exact E
  have h := tendstoInMeasure_ae_unique hfL hf0
  filter_upwards [h] with w hw
  exact (sub_eq_zero.mp hw).symm

