-- Prove2me | solution 1 for Kyprianou.Ch06.boundedClockMixingLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:51:22.281159+00:00
-- url     : https://prove2.me/submissions/fd69eff3-e0f2-4dbf-9fd0-4d41dcbcba6a

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Pass a countable clock integration identity to a bounded right-continuous limit. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (e : Omega → NNReal) (he : Measurable e)
    (Y : NNReal → Omega → Complex)
    (hY : ∀ t, Measurable (Y t))
    (hBound : ∀ t w, ‖Y t w‖ ≤ 1)
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt
      (fun s => Y s w) (Set.Ici t) t)
    (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal)
    (hi : ∀ k, Measurable (idx k))
    (hgrid : ∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t))
    (hMix : ∀ k, (∫ w, Y (grid k (idx k (e w))) w ∂P) =
      ∫ w, (∫ v, Y (grid k (idx k (e w))) v ∂P) ∂P) :
    (∫ w, Y (e w) w ∂P) = ∫ w, (∫ v, Y (e w) v ∂P) ∂P := by
  let t := fun k w => grid k (idx k (e w))
  have hleft : ∀ k, Measurable (fun w => Y (t k w) w) := by
    intro k
    exact (measurable_from_prod_countable_right (f := fun z : Nat × Omega => Y (grid k z.1) z.2)
      (fun n => hY (grid k n))).comp (((hi k).comp he).prodMk measurable_id)
  have hright : ∀ k, Measurable (fun w => ∫ v, Y (t k w) v ∂P) := by
    intro k
    exact (measurable_of_countable
      (fun n => ∫ v, Y (grid k n) v ∂P)).comp ((hi k).comp he)
  have hb (s : NNReal) : ‖∫ v, Y s v ∂P‖ ≤ 1 := by
    calc
      _ ≤ ∫ v, ‖Y s v‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _v : Omega, (1 : Real) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall (hBound s))
      _ = 1 := by simp
  have hl := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => Y (t k w) w) (f := fun w => Y (e w) w)
    (fun _ => 1) (fun k => (hleft k).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun w => hBound (t k w) w)
    (by filter_upwards [hRC] with w hw
        exact (hw (e w)).tendsto.comp (hgrid (e w)))
  have hr := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k w => ∫ v, Y (t k w) v ∂P)
    (f := fun w => ∫ v, Y (e w) v ∂P)
    (fun _ => 1) (fun k => (hright k).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun w => hb (t k w))
    (Eventually.of_forall fun w => by
      apply tendsto_integral_of_dominated_convergence (μ := P) (fun _ => 1)
      · exact fun k => (hY (t k w)).aestronglyMeasurable
      · exact integrable_const _
      · exact fun k => Eventually.of_forall (hBound (t k w))
      · filter_upwards [hRC] with v hv
        exact (hv (e w)).tendsto.comp (hgrid (e w)))
  have hEq : (fun k => ∫ w, Y (t k w) w ∂P) =
      (fun k => ∫ w, ∫ v, Y (t k w) v ∂P ∂P) := funext hMix
  rw [hEq] at hl
  exact tendsto_nhds_unique hl hr
