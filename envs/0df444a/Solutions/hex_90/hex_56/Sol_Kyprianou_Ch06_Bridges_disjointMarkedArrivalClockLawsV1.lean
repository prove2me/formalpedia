-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.disjointMarkedArrivalClockLawsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:09:55.391679+00:00
-- url     : https://prove2.me/submissions/386f0f73-f94a-4789-8651-23da4945de4f

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_8f.hex_2e.Thm_Kyprianou_Ch06_monotoneCountArrivalAEMeasurableV1
import Theorems.hex_28.hex_1b.Thm_Kyprianou_Ch06_twoClockSurvivalAeZeroCountsV1
import Theorems.hex_60.hex_c6.Thm_Kyprianou_Ch06_disjointMarkedZeroCountsJointExponential
import Theorems.hex_64.hex_0a.Thm_Kyprianou_Ch06_jointExponentialTailMarginalsV1
import Theorems.hex_2b.hex_81.Thm_Kyprianou_Ch06_pairClockIndepOfJointSurvivalV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Disjoint finite-intensity restrictions yield independent arrival clocks,
including zero-rate clocks at infinity. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (B D : Set E) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : Disjoint B D) (hFB : n B < ⊤) (hFD : n D < ⊤) :
    let f : Omega → WithTop NNReal := fun w =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N w u B})
    let g : Omega → WithTop NNReal := fun w =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N w u D})
    AEMeasurable f P ∧ AEMeasurable g P ∧ IndepFun f g P ∧
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < f w} =
      ENNReal.ofReal (Real.exp (-((n B).toReal * (s : Real))))) ∧
    (∀ t : NNReal, P {w | (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-((n D).toReal * (t : Real))))) ∧
    (∀ᵐ w ∂P, (0 : WithTop NNReal) < f w ∧ 0 < g w) := by
  dsimp only
  let f : Omega → WithTop NNReal := fun w =>
    sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u B})
  let g : Omega → WithTop NNReal := fun w =>
    sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u D})
  have hf : AEMeasurable f P := monotoneCountArrivalAEMeasurableV1 P
    (fun w t => N w t B) (fun t => hPPP.1 t B hB)
    (hPPP.2.1.mono fun w hw => hw.2.2 B)
  have hg : AEMeasurable g P := monotoneCountArrivalAEMeasurableV1 P
    (fun w t => N w t D) (fun t => hPPP.1 t D hD)
    (hPPP.2.1.mono fun w hw => hw.2.2 D)
  have h (s t : NNReal) : P {w | (s : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-((n B).toReal * (s : Real)))) *
      ENNReal.ofReal (Real.exp (-((n D).toReal * (t : Real)))) := by
    rw [measure_congr (twoClockSurvivalAeZeroCountsV1 P n N hPPP B D hB hD hBD hFB hFD s t)]
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using
      disjointMarkedZeroCountsJointExponential P n N hPPP B D hB hD hBD hFB hFD s t
  obtain ⟨hfst,hsnd,hfactor⟩ :=
    jointExponentialTailMarginalsV1 P f g hf hg (n B).toReal (n D).toReal h
  have hp : ∀ᵐ w ∂P, (0 : WithTop NNReal) < f w ∧ 0 < g w := by
    filter_upwards [twoClockSurvivalAeZeroCountsV1 P n N hPPP B D hB hD hBD hFB hFD 0 0,
      hPPP.2.1] with w hw hzero
    exact hw.mpr ⟨hzero.1 B, hzero.1 D⟩
  exact ⟨hf,hg,pairClockIndepOfJointSurvivalV1 P f g hf hg hfactor,hfst,hsnd,hp⟩
