-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.HRightContinuousOnReachableStatesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:46.678304+00:00
-- url     : https://prove2.me/submissions/ac34f9ab-545d-4ee1-ba84-eb5a921d1104

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_27.hex_b9.Thm_Kyprianou_Ch08_StageB_gou_H_transform_continuous_below_barrier
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (r ν q : ℝ)
    (hY : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hDom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ∃ b > Y t w, HIsIntegrable ψ r ν b) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun (s : ℝ≥0) => Real.exp (-q*(s : ℝ))*Htransform ψ r ν (Y s w)) (Ici t) t := by
  filter_upwards [hY,hDom] with w hw hD
  intro t
  obtain ⟨b,hb,hI⟩ := hD t
  have hC := (Kyprianou.Ch08.StageB.gou_H_transform_continuous_below_barrier ψ r ν b hI).2.2
  have hA : ContinuousAt (Htransform ψ r ν) (Y t w) := hC.continuousAt (Iic_mem_nhds hb)
  have hComp : ContinuousWithinAt (fun s : ℝ≥0 => Htransform ψ r ν (Y s w)) (Ici t) t :=
    hA.comp_continuousWithinAt (f := fun s : ℝ≥0 => Y s w) (hw t)
  have hE : Continuous (fun s : ℝ≥0 => Real.exp (-q*(s : ℝ))) := by fun_prop
  exact hE.continuousWithinAt.mul hComp
