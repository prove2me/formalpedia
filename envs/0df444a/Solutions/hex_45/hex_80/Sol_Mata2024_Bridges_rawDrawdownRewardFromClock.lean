-- Prove2me | solution 1 for Mata2024.Bridges.rawDrawdownRewardFromClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:29.953421+00:00
-- url     : https://prove2.me/submissions/36e3a877-b08a-4cc0-93aa-6ec5ed3364f9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_8a.hex_ef.Thm_Mata2024_Bridges_rawMeasurableDrawdownEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α b : ℝ) (f : ℝ→ℝ) (hf : Measurable f)
    (T : (ℝ≥0→ℝ)→ℝ≥0∞) (hmT : Measurable T) :
    ∃ G : (ℝ≥0→ℝ) → ℝ, Measurable G ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let D (t : ℝ≥0) := LevyExtrema.SBA.runSup p t-p t
        G p = ∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞)<T p then Real.exp (-α*t)*f (b-D t.toNNReal) else 0 := by
  obtain ⟨E,hmE,hE⟩ := Mata2024.Bridges.rawMeasurableDrawdownEvaluation
  let J (z : (ℝ≥0→ℝ)×ℝ) : ℝ :=
    if (z.2.toNNReal:ℝ≥0∞)<T z.1 then Real.exp (-α*z.2)*f (b-E (z.1,z.2.toNNReal)) else 0
  have hmJ : Measurable J := Measurable.ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      (hmT.comp measurable_fst))
    (((measurable_snd.const_mul (-α)).exp).mul
      (hf.comp (measurable_const.sub (hmE.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)))))
    measurable_const
  refine ⟨fun p => ∫ t in Ici (0:ℝ),J (p,t),hmJ.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro p hP h0
  dsimp only
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp [J]
  rw [hE p hP h0]
