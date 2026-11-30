-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.strictExtendedMeanDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:29:54.999141+00:00
-- url     : https://prove2.me/submissions/b3167dc0-496b-4452-b766-3c33526ca4b3

import Theorems.hex_8d.hex_24.Thm_Kyprianou_Ch07_Bridges_finiteMeanPartsIntegrableAndMean
import Theorems.hex_a3.hex_0e.Thm_Kyprianou_Ch07_Bridges_eventuallyPositiveLinearLowerBoundImpliesDrift
import Theorems.hex_1c.hex_79.Thm_Kyprianou_Ch07_exercise7_2StrongLawAllParts
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    (Kyprianou.Ch07.negativeMeanPart P X < Kyprianou.Ch07.positiveMeanPart P X →
      Kyprianou.Ch07.DriftsToPosInfinity P X) ∧
    (Kyprianou.Ch07.positiveMeanPart P X < Kyprianou.Ch07.negativeMeanPart P X →
      Kyprianou.Ch07.DriftsToNegInfinity P X) := by
  have hPos (Y : NNReal → Omega → Real)
      (hY : Kyprianou.Ch06.IsRealLevyProcess P Y)
      (h : Kyprianou.Ch07.negativeMeanPart P Y < Kyprianou.Ch07.positiveMeanPart P Y) :
      Kyprianou.Ch07.DriftsToPosInfinity P Y := by
    have hn : Kyprianou.Ch07.negativeMeanPart P Y < ⊤ := h.trans_le le_top
    by_cases hp : Kyprianou.Ch07.positiveMeanPart P Y = ⊤
    · have hs := (Kyprianou.Ch07.exercise7_2StrongLawAllParts P Y hY).2 ⟨hp,hn⟩
      filter_upwards [hs] with w hw
      exact Kyprianou.Ch07.Bridges.eventuallyPositiveLinearLowerBoundImpliesDrift
        (fun t => Y t w) 1 (by norm_num) (tendsto_atTop.1 hw 1)
    · obtain ⟨hi,he⟩ :=
        Kyprianou.Ch07.Bridges.finiteMeanPartsIntegrableAndMean P Y (hY.1 1) (lt_top_iff_ne_top.mpr hp) hn
      let c := ∫ w, Y 1 w ∂P
      have hc : 0<c := by
        dsimp [c]
        rw [he]
        exact sub_pos.mpr ((ENNReal.toReal_lt_toReal hn.ne hp).2 h)
      have hs := ((Kyprianou.Ch07.exercise7_2StrongLawAllParts P Y hY).1 hi).2.2
      filter_upwards [hs] with w hw
      have hevent := (tendsto_order.1 hw).1 (c/2) (by change c/2<c; linarith)
      exact Kyprianou.Ch07.Bridges.eventuallyPositiveLinearLowerBoundImpliesDrift
        (fun t => Y t w) (c/2) (by positivity) (hevent.mono fun _ ht => ht.le)
  refine ⟨hPos X hX,?_⟩
  intro h
  let Y (t : NNReal) (w : Omega) := -X t w
  have hY := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hswap : Kyprianou.Ch07.negativeMeanPart P Y = Kyprianou.Ch07.positiveMeanPart P X := by
    unfold Kyprianou.Ch07.negativeMeanPart Kyprianou.Ch07.positiveMeanPart
    simp [Y]
  have hswap' : Kyprianou.Ch07.positiveMeanPart P Y = Kyprianou.Ch07.negativeMeanPart P X := rfl
  have hp := hPos Y hY (by rw [hswap,hswap']; exact h)
  filter_upwards [hp] with w hw
  apply tendsto_atBot.2
  intro B
  filter_upwards [tendsto_atTop.1 hw (-B)] with t ht
  change -X t w ≥ -B at ht
  linarith
