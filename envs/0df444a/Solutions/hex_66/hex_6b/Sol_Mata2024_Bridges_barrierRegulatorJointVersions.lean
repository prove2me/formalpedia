-- Prove2me | solution 1 for Mata2024.Bridges.barrierRegulatorJointVersions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:01:57.791439+00:00
-- url     : https://prove2.me/submissions/734cb198-fda2-479e-9078-08ce17ad4549

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (x : ℝ) :
    ∃ V : Ω×ℝ→ℝ, Measurable V ∧ (∀ᵐ ω ∂P, ∀ t,V (ω,t)=x+M.X t.toNNReal ω) ∧
      ∀ a > 0, ∃ L R : Ω×ℝ→ℝ, Measurable L ∧ Measurable R ∧
        ∀ᵐ ω ∂P, ∀ t,L (ω,t)=(barrier M a x).L t.toNNReal ω ∧
          R (ω,t)=(barrier M a x).R t.toNNReal ω := by
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P
    (fun t ω => x+M.X t ω)
    (fun t => measurable_const.add ((M.adapted t).mono (F.le t) le_rfl))
    (M.levy.cadlag_ae.mono (fun ω h t => continuousWithinAt_const.add (h t).1))
  refine ⟨V,hmV,hV,?_⟩
  intro a ha
  let π := barrier M a x
  have H := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1.1
  obtain ⟨L,hmL,hL⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P π.L
    (fun t => (H.1 t).mono (F.le t) le_rfl) (H.2.2.mono (fun _ h => h.2.2.2.2.1))
  obtain ⟨R,hmR,hR⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P π.R
    (fun t => (H.2.1 t).mono (F.le t) le_rfl) (H.2.2.mono (fun _ h => h.2.2.2.2.2))
  refine ⟨L,R,hmL,hmR,?_⟩
  filter_upwards [hL,hR] with ω hl hr
  exact fun t => ⟨hl t,hr t⟩
