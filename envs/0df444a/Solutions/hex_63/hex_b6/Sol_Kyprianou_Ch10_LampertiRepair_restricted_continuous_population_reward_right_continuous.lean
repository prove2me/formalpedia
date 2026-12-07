-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.restricted_continuous_population_reward_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:24:34.188074+00:00
-- url     : https://prove2.me/submissions/e3f042c5-d7ef-4805-9573-f533898dc9d4

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x : Time) (A : Set Ω)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hVersion : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w)
    (G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hB : ∀ z, ‖G z‖ ≤ B) :
    let E := fun t : ℝ => ∫ w in A, G (Y.process t.toNNReal w) ∂Y.law x
    StronglyMeasurable E ∧
       (∀ t, ContinuousWithinAt E (Ici t) t) ∧
       (∀ t, ‖E t‖ ≤ B * ((Y.law x).restrict A Set.univ).toReal) := by

  let P := (Y.law x).restrict A
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  letI : IsFiniteMeasure P := by dsimp [P]; infer_instance
  let E := fun t : ℝ => ∫ w, G (Y.process t.toNNReal w) ∂P
  change StronglyMeasurable E ∧ _ ∧ _
  have eVersion : ∀ t : ℝ, E t = ∫ w, G (H (t,w)) ∂P := by
    intro t
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hVersion (s := A)] with w hw
    rw [hw t]
  have hE : StronglyMeasurable E := by
    have Hm : StronglyMeasurable (fun t : ℝ => ∫ w, G (H (t,w)) ∂P) :=
      (hG.measurable.comp hH).stronglyMeasurable.integral_prod_right'
    rw [show E = (fun t : ℝ => ∫ w, G (H (t,w)) ∂P) from funext eVersion]
    exact Hm
  refine ⟨hE, ?_, ?_⟩
  · intro t
    apply tendsto_integral_filter_of_dominated_convergence (μ := P) (fun _ => B)
    · exact Eventually.of_forall fun s =>
        (hG.measurable.comp (Y.measurable_coordinate s.toNNReal)).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun w => hB _
    · exact integrable_const B
    · filter_upwards [ae_restrict_of_ae (hY x) (s := A)] with w hw
      have hI : ∀ᶠ s in 𝓝[≥] t, s ∈ Ici t := self_mem_nhdsWithin
      have hT : Tendsto Real.toNNReal (𝓝[≥] t) (𝓝[≥] t.toNNReal) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt,
          hI.mono (fun s hs => Real.toNNReal_mono hs)⟩
      exact hG.continuousAt.tendsto.comp ((hw.1 t.toNNReal).comp hT)
  · intro t
    change ‖∫ w, G (Y.process t.toNNReal w) ∂P‖ ≤ B * (P univ).toReal
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => hB _)
