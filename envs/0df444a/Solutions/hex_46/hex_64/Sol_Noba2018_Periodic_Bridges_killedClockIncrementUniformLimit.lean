-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedClockIncrementUniformLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:55:34.067508+00:00
-- url     : https://prove2.me/submissions/b6dde720-71eb-42c0-adec-5f9a346d2e53

import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_c3.hex_be.Thm_Noba2018_Periodic_Bridges_actualKilledCenteredMoment
import Theorems.hex_50.hex_31.Thm_Noba2018_Periodic_Bridges_clockChiSquareRationalLimit
import Theorems.hex_11.hex_db.Thm_Noba2018_Periodic_Bridges_killedMassRectangle
import Theorems.hex_6f.hex_90.Thm_Noba2018_Periodic_Bridges_exponentialSquareTail
import Theorems.hex_bb.hex_c4.Thm_Noba2018_Periodic_Bridges_exponentialSquareModulus
import Theorems.hex_a2.hex_cb.Thm_Noba2018_Periodic_Bridges_uniformKilledTestExpectation
import Theorems.hex_46.hex_6e.Thm_Noba2018_Periodic_Bridges_linearExponentialEnvelope
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q b : ℝ) (hq : 0 < q) (hb : 0 ≤ b) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Icc 0 b, Integrable X (M r y) ∧ |∫ w, X w ∂M r y| < ε := by
  letI : IsProbabilityMeasure P := L.isProbability
  let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  obtain ⟨hX,hτ,hSupp⟩ := Noba2018.Periodic.Bridges.killedClockMeasurableSupport L q
  let E (r : ℝ) := r/(r+(q-L.ψ (2*1)))-2*(r/(r+(q-L.ψ 1)))+r/(r+q)
  have hE := Noba2018.Periodic.Bridges.clockChiSquareRationalLimit q (q-L.ψ 1) (q-L.ψ (2*1))
  have hMod := Noba2018.Periodic.Bridges.exponentialSquareModulus id (-b) 1 (b+1)
    (by linarith) continuousAt_id
    (by simpa using Noba2018.Periodic.Bridges.linearExponentialEnvelope b hb)
    (fun d hd => Noba2018.Periodic.Bridges.exponentialSquareTail 1 d zero_lt_one hd)
  have hH := Noba2018.Periodic.Bridges.actualKilledCenteredMoment L q 1 hq zero_lt_one
  have H := Noba2018.Periodic.Bridges.uniformKilledTestExpectation M (Icc 0 b) X hX
    id measurable_id 1 (-b) E hE hMod ?_ ?_ ?_ ?_
  · simpa only [Function.id_comp,id_eq,sub_zero] using H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    intro y hy
    exact (Noba2018.Periodic.Bridges.killedMassRectangle P (τ y) (hτ y) q r 0 hq.le hr le_rfl).1
  · apply Eventually.of_forall
    intro r y hy
    exact (hSupp r y hy.1).mono (fun w hw => (neg_le_neg hy.2).trans hw)
  · filter_upwards [hH] with r hr
    exact fun y _ => hr y
  · intro ε hε
    exact Eventually.of_forall (fun r y hy => by simpa using hε)
