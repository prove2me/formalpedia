-- Prove2me | solution 1 for Mata2024.Bridges.boundedRawUpperReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:41.259434+00:00
-- url     : https://prove2.me/submissions/d3607fd3-7e7b-45a7-96e3-b00aa4420bfc

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_33.hex_14.Thm_Mata2024_Bridges_rawUpperKilledOccupationJoint
import Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α b C : ℝ) (hα : 0<α) (hb : 0≤b) (hC : 0≤C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    ∃ G : ℝ×(ℝ≥0→ℝ)→ℝ, Measurable G ∧ (∀ p, ‖G p‖≤C/α) ∧
      ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*f (Y t.toNNReal ()) else 0 := by
  obtain ⟨K,hmK,hK⟩ := Mata2024.Bridges.rawUpperKilledOccupationJoint α b hb f hf
  let c := C/α
  let G (p : ℝ×(ℝ≥0→ℝ)) := min c (max (-c) (K p))
  have hc : 0≤c := div_nonneg hC hα.le
  have hmG : Measurable G := measurable_const.min (measurable_const.max hmK)
  have HB (p : ℝ×(ℝ≥0→ℝ)) : ‖G p‖≤c := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩
  refine ⟨G,hmG,HB,?_⟩
  intro x p hP h0
  let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
  let T : ℝ≥0∞ := strictBelow Y 0 ()
  obtain ⟨V,hmV,hV⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have HY (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s ()) (Ici t) t :=
    continuousWithinAt_const.sub ((continuousWithinAt_const.max
      ((Noba2021.Bridges.runningSupForCadlag p hP h0).2.2 t)).sub (hP t).1)
  have hYm : Measurable (fun t => Y t ()) := by
    have H := hmV.comp (measurable_const.prodMk measurable_id :
      Measurable (fun t : ℝ≥0 => ((fun s => Y s ()),t)))
    change Measurable (fun t : ℝ≥0 => V ((fun s => Y s ()),t)) at H
    rwa [funext (hV _ HY)] at H
  have E := hK x p hP h0
  dsimp only at E ⊢
  have H := (Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC _ (hf.comp hYm)
    (fun t => hB (Y t ())) T).2
  change K (x,p)=∫ t in Ici (0:ℝ),
    if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*(f ∘ fun t => Y t ()) t.toNNReal else 0 at E
  rw [← E] at H
  have Kb := abs_le.mp (by simpa only [Real.norm_eq_abs] using H : |K (x,p)|≤c)
  change min c (max (-c) (K (x,p))) = _
  rw [max_eq_right Kb.1,min_eq_right Kb.2]
  exact E
