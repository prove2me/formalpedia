-- Prove2me | solution 1 for Mata2024.Bridges.rightContinuousProcessJointVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:45:27.46772+00:00
-- url     : https://prove2.me/submissions/704b8426-f68f-4617-99f8-6c8576c87214

import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0→Ω→ℝ) (hm : ∀ t,Measurable (X t))
    (hX : ∀ᵐ ω ∂P, ∀ t,ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    ∃ V : Ω×ℝ → ℝ, Measurable V ∧ ∀ᵐ ω ∂P, ∀ t,V (ω,t)=X t.toNNReal ω := by
  obtain ⟨E,hmE,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let Y (ω : Ω) (t : ℝ≥0) := X t ω
  have hmY : Measurable Y := measurable_pi_lambda _ hm
  let V (z : Ω×ℝ) := E (Y z.1,z.2.toNNReal)
  refine ⟨V,hmE.comp ((hmY.comp measurable_fst).prodMk measurable_snd.real_toNNReal),?_⟩
  exact hX.mono (fun ω h t => hE (Y ω) h t.toNNReal)
