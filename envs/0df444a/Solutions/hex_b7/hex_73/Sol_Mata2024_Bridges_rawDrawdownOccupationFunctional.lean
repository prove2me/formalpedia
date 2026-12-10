-- Prove2me | solution 1 for Mata2024.Bridges.rawDrawdownOccupationFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:01:43.264523+00:00
-- url     : https://prove2.me/submissions/064a80d7-1cc2-4ce6-9e24-8c8d193966f1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_8a.hex_ef.Thm_Mata2024_Bridges_rawMeasurableDrawdownEvaluation
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (α b : ℝ) (f : ℝ→ℝ) (hf : Measurable f) :
    ∃ G : (ℝ≥0→ℝ) → ℝ, Measurable G ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let D (t : ℝ≥0) := LevyExtrema.SBA.runSup p t-p t
        let τ := firstAbove (fun t (_ : Unit) => D t) b ()
        G p = ∫ t in Ici (0:ℝ),
          if (t.toNNReal:WithTop ℝ≥0)<τ then Real.exp (-α*t)*f (b-D t.toNNReal) else 0 := by
  obtain ⟨E,hmE,hE⟩ := Mata2024.Bridges.rawMeasurableDrawdownEvaluation
  obtain ⟨T,hmT,hT⟩ := Noba2021.Bridges.measurableReflectedExitFunctional 0 b le_rfl
  let J (z : (ℝ≥0→ℝ)×ℝ) : ℝ :=
    if (z.2.toNNReal:ℝ≥0∞)<T z.1 then Real.exp (-α*z.2)*f (b-E (z.1,z.2.toNNReal)) else 0
  have hmJ : Measurable J := Measurable.ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      (hmT.comp measurable_fst))
    (((measurable_snd.const_mul (-α)).exp).mul
      (hf.comp (measurable_const.sub (hmE.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)))))
    measurable_const
  refine ⟨fun p => ∫ t in Ici (0:ℝ),J (p,t),
    hmJ.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro p hP h0
  have H (t : ℝ≥0) : 0 ≤ LevyExtrema.SBA.runSup p t :=
    ((Noba2021.Bridges.runningSupForCadlag p hP h0).2.1 t).2
  have he : T p = (firstAbove
      (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) b () : ℝ≥0∞) := by
    simpa only [fun t => max_eq_right (H t)] using hT p hP h0
  dsimp only
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only [J]
  rw [hE p hP h0,he]
  split_ifs <;> first | rfl | contradiction
