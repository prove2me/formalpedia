-- Prove2me | solution 1 for Mata2024.Bridges.observedSegmentAtHorizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:45.151384+00:00
-- url     : https://prove2.me/submissions/9b1aabed-f0ac-42a7-9e5a-36b3f00baf46

import Theorems.hex_b7.hex_ee.Thm_Mata2024_Bridges_rightContinuousJointEvaluation
import Theorems.hex_14.hex_ac.Thm_Mata2024_Bridges_stoppedTimeClippedMeasurability
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : Adapted F Z)
    (hC : ∀ ω s, ContinuousWithinAt (fun u => Z u ω) (Ici s) s)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    let D (s : ℝ≥0) (ω : Ω) := Z (min t (min t (τ ω)+s)) ω-Z (min t (τ ω)) ω
    (∀ s, Measurable[F t] (D s)) ∧ (∀ ω s, ContinuousWithinAt (fun u => D u ω) (Ici s) s) ∧
      ∀ ω, D 0 ω = 0 := by
  dsimp only
  let V (s : ℝ≥0) (ω : Ω) := Z (min t s) ω
  have hc (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => V u ω) (Ici s) s :=
    ContinuousWithinAt.comp (f := fun u : ℝ≥0 => min t u)
      (g := fun u : ℝ≥0 => Z u ω) (hC ω (min t s))
      (continuous_const.min continuous_id).continuousWithinAt
      (fun _ hu => show min t s ≤ min t _ from min_le_min_left t hu)
  have hJ : Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (F t)] (fun z : ℝ≥0 × Ω => V z.1 z.2) :=
    @Mata2024.Bridges.rightContinuousJointEvaluation Ω (F t) V
      (fun s => (hZ (min t s)).mono (F.mono (min_le_left _ _)) le_rfl) hc
  have hτt := Mata2024.Bridges.stoppedTimeClippedMeasurability F τ hτ t
  have hS (s : ℝ≥0) : Measurable[F t] (fun ω => V (min t (τ ω)+s) ω) :=
    hJ.comp ((hτt.add_const s).prodMk measurable_id)
  have h₀ : Measurable[F t] (fun ω => Z (min t (τ ω)) ω) := by
    simpa [V,min_assoc] using hS 0
  refine ⟨fun s => (hS s).sub h₀,?_,fun ω => by simp [V,min_assoc]⟩
  intro ω s
  change ContinuousWithinAt (fun u => V (min t (τ ω)+u) ω-Z (min t (τ ω)) ω) (Ici s) s
  have hadd : ContinuousWithinAt (fun u : ℝ≥0 => min t (τ ω)+u) (Ici s) s :=
    (continuous_const.add continuous_id).continuousWithinAt
  have hmap : MapsTo (fun u : ℝ≥0 => min t (τ ω)+u) (Ici s) (Ici (min t (τ ω)+s)) :=
    fun _ hu => show min t (τ ω)+s ≤ min t (τ ω)+_ from add_le_add_right hu _
  exact ((hc ω (min t (τ ω)+s)).comp hadd hmap).sub_const _
