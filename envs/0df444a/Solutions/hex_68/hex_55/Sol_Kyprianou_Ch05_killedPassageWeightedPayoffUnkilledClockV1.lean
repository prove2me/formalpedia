-- Prove2me | solution 1 for Kyprianou.Ch05.killedPassageWeightedPayoffUnkilledClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:07:27.343474+00:00
-- url     : https://prove2.me/submissions/269741ae-70ed-431a-a607-e813f980006e

import Mathlib.Tactic.Ring
import Theorems.hex_37.hex_a8.Thm_Kyprianou_Ch05_killedPathWeightedRandomClockSurvivalV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (x alpha beta : ℝ) (T : (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ f, Monotone f → f 0 = 0 →
      T f = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : ∀ᵐ w ∂P, T (fun t => Y t w) ≠ ⊤) (s : NNReal) :
    let r := fun w => (T (fun t => Y t w)).toNNReal
    (∫⁻ w, ENNReal.ofReal (if PassageFinite Y death x w ∧
        ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w
      then Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : ℝ)
        - beta * Y (passageFiniteTime Y death x w+s) w) else 0) ∂P) =
    ∫⁻ w, ENNReal.ofReal (Real.exp (-(alpha+eta)*((r w+s : NNReal) : ℝ)
      - beta * Y (r w+s) w)) ∂P  := by
  classical
  dsimp only
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  let r : (NNReal → ℝ) → NNReal := fun f => (T f).toNNReal+s
  let C : (NNReal → ℝ) → ENNReal := fun f => T f + (s : ENNReal)
  let H : (NNReal → ℝ) → ENNReal := fun f =>
    ENNReal.ofReal (Real.exp (-alpha*(r f : ℝ)-beta*E (f,r f)))
  have hr : Measurable r := (ENNReal.measurable_toNNReal.comp hTm).add measurable_const
  have hC : Measurable C := hTm.add measurable_const
  have hEval : Measurable (fun f => E (f,r f)) := hEm.comp (measurable_id.prodMk hr)
  have hH : Measurable H := by fun_prop
  have hK : Measurable (fun f => if C f ≠ ⊤ then
      H f * ENNReal.ofReal (Real.exp (-eta*(C f).toReal)) else 0) :=
    Measurable.ite (measurableSet_eq_fun hC measurable_const).compl
      (by fun_prop) measurable_const
  have hclock : ∀ᵐ w ∂P, C (W w) = (r (W w) : ENNReal) := by
    filter_upwards [hfin] with w hw
    dsimp [C,r,W] at *
    rw [ENNReal.coe_toNNReal hw]
  calc
    _ = ∫⁻ w, if C (W w) < (death w : ENNReal) then H (W w) else 0 ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hclock,hfin,hKilled.1.2,hKilled.1.1.cadlag_ae] with w hc hf hm hcad
      have ht := strictKilledClockFromUnkilledV1 Y death x w (T (W w))
        (hT _ hm (congrFun hKilled.1.1.start_zero w))
      have hEw := hE (W w) (fun t => (hcad t).1) (r (W w))
      by_cases ha : T (W w) < (death w : ENNReal)
      · rw [if_pos ha] at ht
        have hpass : PassageFinite Y death x w := by
          unfold PassageFinite
          rw [ht]
          exact hf
        have htime : passageFiniteTime Y death x w = (T (W w)).toNNReal :=
          congrArg ENNReal.toNNReal ht
        rw [hc]
        by_cases hs : (r (W w) : WithTop NNReal) < death w
        · have hs' : (r (W w) : ENNReal) < (death w : ENNReal) := hs
          have hactual : PassageFinite Y death x w ∧
              ((passageFiniteTime Y death x w+s : NNReal) : WithTop NNReal) < death w :=
            ⟨hpass, by rw [htime]; exact hs⟩
          rw [if_pos hactual, if_pos hs', htime]
          simp only [H,hEw,r,W]
        · have hs' : ¬ (r (W w) : ENNReal) < (death w : ENNReal) := hs
          have hactual : ¬ (PassageFinite Y death x w ∧
              ((passageFiniteTime Y death x w+s : NNReal) : WithTop NNReal) < death w) :=
            fun h => hs (by
              change (((T (W w)).toNNReal+s : NNReal) : WithTop NNReal) < death w
              rw [← htime]
              exact h.2)
          rw [if_neg hactual, if_neg hs', ENNReal.ofReal_zero]
      · rw [if_neg ha] at ht
        have hpass : ¬ PassageFinite Y death x w := fun h => h ht
        have hn : ¬ C (W w) < (death w : ENNReal) :=
          fun h => ha ((le_self_add : T (W w) ≤ C (W w)).trans_lt h)
        simp [hpass, hn]
    _ = ∫⁻ f, if C f ≠ ⊤ then
        H f * ENNReal.ofReal (Real.exp (-eta*(C f).toReal)) else 0 ∂(P.map W) :=
      killedPathWeightedRandomClockSurvivalV1 P Y death eta hKilled C hC H hH
    _ = _ := by
      rw [lintegral_map' hK.aemeasurable hW]
      apply lintegral_congr_ae
      filter_upwards [hclock,hKilled.1.1.cadlag_ae] with w hc hcad
      rw [hc, if_pos ENNReal.coe_ne_top, ENNReal.coe_toReal]
      dsimp [H]
      rw [hE (W w) (fun t => (hcad t).1), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
      congr 2
      dsimp [r,W]
      ring
