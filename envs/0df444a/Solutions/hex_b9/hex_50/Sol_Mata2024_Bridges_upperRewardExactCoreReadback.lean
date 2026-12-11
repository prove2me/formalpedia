-- Prove2me | solution 1 for Mata2024.Bridges.upperRewardExactCoreReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:38.372345+00:00
-- url     : https://prove2.me/submissions/fb5ee171-51e8-4f82-9b1d-2d70309348d3

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_33.hex_14.Thm_Mata2024_Bridges_rawUpperKilledOccupationJoint
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b : ℝ) (hb : 0 ≤ b) (f : ℝ→ℝ) (hf : Measurable f) :
    ∃ G : ℝ×(ℝ≥0→ℝ)→ℝ, Measurable G ∧
      (∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let U (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let D : ℝ≥0∞ := strictBelow U 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < D then Real.exp (-q*t)*f (U t.toNNReal ()) else 0) ∧
      ∀ x,Hres M q b f x=∫ w,G (x,fun t => M.X t w) ∂P := by
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.rawUpperKilledOccupationJoint q b hb f hf
  refine ⟨G,hmG,hG,?_⟩
  intro x
  apply integral_congr_ae
  filter_upwards [M.levy.cadlag_ae] with w hw
  have E := hG x (fun t => M.X t w) hw (congrFun M.levy.start_zero w)
  rw [E]
  rfl
